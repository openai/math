module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Parade
public import Mathlib.LinearAlgebra.Prod

/-!
# Building tensor sites from two sites
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {O : Type} [CommRing O]

def Draft.prod (A B : Draft O) : Draft O where
  R := A.R × B.R
  Obj p := A.Obj p.1 ∧ B.Obj p.2
  obj_zero := ⟨A.obj_zero,B.obj_zero⟩
  idem h := Prod.ext (A.idem h.1) (B.idem h.2)
  obj_add h k f g :=
    ⟨A.obj_add h.1 k.1 (congrArg Prod.fst f) (congrArg Prod.fst g),
     B.obj_add h.2 k.2 (congrArg Prod.snd f) (congrArg Prod.snd g)⟩
  units x y := by
    obtain ⟨u,h,⟨xl,xr⟩,yl,yr⟩ := A.units x.1 y.1
    obtain ⟨v,k,⟨ml,mr⟩,nl,nr⟩ := B.units x.2 y.2
    exact ⟨(u,v),⟨h,k⟩,⟨Prod.ext xl ml,Prod.ext xr mr⟩,Prod.ext yl nl,Prod.ext yr nr⟩
  t := (LinearMap.prodMapLinear ..).comp (A.t.prodMap B.t)
  e := (A.e,B.e)
  tt _ _ _ _ := Prod.ext (A.tt ..) (B.tt ..)
  obj_e := ⟨A.obj_e,B.obj_e⟩
  obj_t h k := ⟨A.obj_t h.1 k.1,B.obj_t h.2 k.2⟩
  te := Prod.ext A.te B.te

lemma Between.pair {M N P X Y : Type} [Mul M] [Mul N] [Mul P] [Mul X] [Mul Y]
    {F G a b : M → X} {H K c d : N → Y} (h : Between F G a b) (k : Between H K c d)
    (l : P → M) (r : P → N)
    (hl : ∀ x y, l (x*y) = l x * l y) (hr : ∀ x y, r (x*y) = r x * r y) :
    Between (fun p => (F (l p),H (r p))) (fun p => (G (l p),K (r p)))
      (fun p => (a (l p),c (r p))) (fun p => (b (l p),d (r p))) := by
  constructor
  all_goals intro x y; rw [hl,hr]
  · exact Prod.ext (h.fr ..) (k.fr ..)
  · exact Prod.ext (h.fl ..) (k.fl ..)
  · exact Prod.ext (h.gr ..) (k.gr ..)
  · exact Prod.ext (h.gl ..) (k.gl ..)
  · exact Prod.ext (h.fg ..) (k.fg ..)
  · exact Prod.ext (h.gf ..) (k.gf ..)

def Site.prod (A B : Site O) : Site O where
  toDraft := A.toDraft.prod B.toDraft
  L := A.L.prodMap B.L
  Linv := A.Linv.prodMap B.Linv
  Rho := A.Rho.prodMap B.Rho
  Rinv := A.Rinv.prodMap B.Rinv
  B := (LinearMap.prodMapLinear ..).comp (A.B.prodMap B.B)
  A := ((LinearMap.prodMapLinear ..).comp (A.A.prodMap B.A)).compr₂
    (LinearMap.prodMapLinear ..)
  Ainv := ((LinearMap.prodMapLinear ..).comp (A.Ainv.prodMap B.Ainv)).compr₂
    (LinearMap.prodMapLinear ..)
  left := A.left.pair B.left Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
  right := A.right.pair B.right Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
  braid := A.braid.pair B.braid
    (P:=(A.R × B.R) × (A.R × B.R))
    (fun p => (p.1.1,p.2.1)) (fun p => (p.1.2,p.2.2))
    (fun _ _ => rfl) (fun _ _ => rfl)
  assoc := A.assoc.pair B.assoc
    (P:=(A.R × B.R) × (A.R × B.R) × (A.R × B.R))
    (fun p => (p.1.1,p.2.1.1,p.2.2.1)) (fun p => (p.1.2,p.2.1.2,p.2.2.2))
    (fun _ _ => rfl) (fun _ _ => rfl)
  pentagon h i j k := Prod.ext (A.pentagon h.1 i.1 j.1 k.1) (B.pentagon h.2 i.2 j.2 k.2)
  hexagon h i j := Prod.ext (A.hexagon h.1 i.1 j.1) (B.hexagon h.2 i.2 j.2)
  triangle h i := Prod.ext (A.triangle h.1 i.1) (B.triangle h.2 i.2)
  Le := Prod.ext A.Le B.Le
  Re := Prod.ext A.Re B.Re
  Be := Prod.ext A.Be B.Be
  Ae := Prod.ext A.Ae B.Ae

structure Duo (A B : Site O) (D : Draft O) where
  j : A.R →ₗ[O] B.R →ₗ[O] D.R
  mul (a b c d) : j a b * j c d = j (a*c) (b*d)
  t (a b c d) : D.t (j a b) (j c d) = j (A.t a c) (B.t b d)
  e : j A.e B.e = D.e
  obj {a b} : A.Obj a → B.Obj b → D.Obj (j a b)

namespace Duo
variable {X Y : Site O} {D : Draft O} (d : Duo X Y D)

def parade : Parade (X.prod Y) D where
  i p := d.j p.1 p.2
  mul _ _ := d.mul ..
  t _ _ := d.t ..
  e := d.e

abbrev Good := d.parade.Good

theorem good
    (gen : ∀ p : D.R → Prop, (∀ x y, p (d.j x y)) →
      (∀ v w, p v → p w → p (v+w)) →
      (∀ (c : O) v, p v → p (c • v)) → ∀ x, p x) :
    d.Good :=
  Parade.Spans.good (fun p h => gen p (fun x y => h (x,y)))

theorem good_of_span
    (gen : Submodule.span O (Set.range fun p : X.R × Y.R => d.j p.1 p.2) = ⊤) :
    d.Good := by
  apply d.good
  intro p pure add smul x
  have hx := (gen.symm ▸ (Submodule.mem_top (R:=O) (x:=x)))
  refine Submodule.span_induction (p:=fun y _ => p y) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨v,w⟩,rfl⟩; exact pure v w
  · simpa using pure 0 0
  · exact fun _ _ _ _ => add _ _
  · exact fun _ _ _ => smul _ _

def site (h : d.Good) : Site O := d.parade.site h

variable (h : d.Good)

theorem L (x y) : (d.site h).L (d.j x y) = d.j (X.L x) (Y.L y) :=
  d.parade.L h (x,y)
theorem Rho (x y) : (d.site h).Rho (d.j x y) = d.j (X.Rho x) (Y.Rho y) :=
  d.parade.Rho h (x,y)
theorem B (x y v w) : (d.site h).B (d.j x y) (d.j v w) = d.j (X.B x v) (Y.B y w) :=
  d.parade.B h (x,y) (v,w)
theorem A (x y v w r s) :
    (d.site h).A (d.j x y) (d.j v w) (d.j r s) = d.j (X.A x v r) (Y.A y w s) :=
  d.parade.assoc h (x,y) (v,w) (r,s)

def left : X.Hom (d.site h) where
  map := d.j.flip Y.e
  e := d.e
  obj hx := d.obj hx Y.obj_e
  mul x y := by
    simpa only [Y.idem Y.obj_e] using! (d.mul x Y.e y Y.e).symm
  t x y := by
    simpa only [Y.te] using! (d.t x Y.e y Y.e).symm
  L x := by
    simpa only [Y.Le] using! (d.L h x Y.e).symm
  Rho x := by
    simpa only [Y.Re] using! (d.Rho h x Y.e).symm
  B x y := by
    simpa only [Y.Be] using! (d.B h x Y.e y Y.e).symm
  A x y z := by
    simpa only [Y.Ae] using! (d.A h x Y.e y Y.e z Y.e).symm

theorem left_apply (x) : d.left h x = d.j x Y.e := rfl

def right : Y.Hom (d.site h) where
  map := d.j X.e
  e := d.e
  obj hx := d.obj X.obj_e hx
  mul x y := by
    simpa only [X.idem X.obj_e] using! (d.mul X.e x X.e y).symm
  t x y := by
    simpa only [X.te] using! (d.t X.e x X.e y).symm
  L x := by
    simpa only [X.Le] using! (d.L h X.e x).symm
  Rho x := by
    simpa only [X.Re] using! (d.Rho h X.e x).symm
  B x y := by
    simpa only [X.Be] using! (d.B h X.e x X.e y).symm
  A x y z := by
    simpa only [X.Ae] using! (d.A h X.e x X.e y X.e z).symm

theorem right_apply (x) : d.right h x = d.j X.e x := rfl
