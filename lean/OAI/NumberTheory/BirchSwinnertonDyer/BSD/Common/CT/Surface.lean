module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT.Vanishing

/-!
# Vanishing in negative twists

Use a bicomplex in (x,y), horizontally Čech in x,
vertically augmented Čech in y. Exactness on rows q > 0,
together with vertical exactness available after restriction
to the diagonal, implies that a horizontal cocycle in row zero
becomes a coboundary horizontally upon restriction.

`Surface.vanish`: use this principle with coefficients
P(x) ⊗ L(x−y), assuming vanishing hypothesis in x for all y
and generation in L. Use a section of L nonvanishing at the
origin to pass from P(x) to these coefficients; on diagonal
restriction we can cancel the L. This gives vanishing for P.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT

open CategoryTheory

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  {X Y Z : Sch R} {f : R →+* S} {g : R →+* T} {h : R →+* U}

open Simplex

namespace Double

variable {L : LineBundle X} {D E : Decor X} {p q : ℕ}

/-- Bidegree (p,q) uses p+1 decorations of type D, q of type E. -/
abbrev B (L : LineBundle X) (D E : Decor X) (p q : ℕ) :=
  Form L ((D.tuple (p+1)).pair (E.tuple q))

def H (α : B L D E p q) : B L D E (p+1) q where
  app x de := del (fun d => α.app x (d,de.2)) de.1
  naturality {_ _ _ _ _ _ x y} i w e de :=
    del_naturality (D.map i w e) (L.map i w e)
      (fun d => α.app x (d,de.2))
      (fun d => α.app y (d,(E.tuple q).map i w e de.2))
      (fun d => α.naturality i w e (d,de.2)) de.1

def V (α : B L D E p q) : B L D E p (q+1) where
  app x de := del (fun d => α.app x (de.1,d)) de.2
  naturality {_ _ _ _ _ _ x y} i w e de :=
    del_naturality (E.map i w e) (L.map i w e)
      (fun d => α.app x (de.1,d))
      (fun d => α.app y ((D.tuple _).map i w e de.1,d))
      (fun d => α.naturality i w e (de.1,d)) de.2

theorem interchange {A C M : Type} [AddCommGroup M]
    (s : (Fin p → A) → Fn C M q)
    (d : Fin (p+1) → A) (e : Fin (q+1) → C) :
    del (fun d => del (s d) e) d =
      del (fun y => del (fun x => s x y) d) e := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [← Fin.cons_self_tail d, del_cons]
    simp only [del_cons]
    exact (congrArg (del (s (Fin.tail d)) e - ·)
      (ih (head (d 0) s) (Fin.tail d))).trans
      (congrFun (del_sub _ _) e).symm

theorem hv (α : B L D E p q) : H (V α) = V (H α) :=
  Form.ext fun x de => interchange (fun d e => α.app x (d,e)) de.1 de.2

theorem vv (α : B L D E p q) : V (V α) = 0 :=
  Form.ext fun x de => congrFun (del_del (fun e => α.app x (de.1,e))) de.2

theorem hh (α : B L D E p q) : H (H α) = 0 :=
  Form.ext fun x de => congrFun (del_del (fun d => α.app x (d,de.2))) de.1

theorem hsub (α β : B L D E p q) : H (α - β) = H α - H β :=
  Form.ext fun x de => congrFun
    (del_sub (fun d => α.app x (d,de.2)) (fun d => β.app x (d,de.2))) de.1

theorem vsub (α β : B L D E p q) : V (α - β) = V α - V β :=
  Form.ext fun x de => congrFun
    (del_sub (fun d => α.app x (de.1,d)) (fun d => β.app x (de.1,d))) de.2

theorem hzero : H (0 : B L D E p q) = 0 := by
  simpa using hsub (0 : B L D E p q) 0

theorem vzero : V (0 : B L D E p q) = 0 := by
  simpa using vsub (0 : B L D E p q) 0

theorem vzero_injective (α : B L D D p 0) (h : V α = 0) : α = 0 := by
  refine Form.ext ?_
  rintro _ _ f x ⟨d,e⟩
  let w : Fin 1 → _ := fun _ => d 0
  change Fin 0 → D.obj x at e
  rw [Subsingleton.elim e (Fin.tail w)]
  exact congr($(h).app x (d,w))

/-- Contract vertically by reusing the first horizontal decoration. -/
theorem vexact (α : B L D D p (q+1)) (h : V α = 0) :
    ∃ β, V β = α := by
  let β : B L D D p q := {
    app := fun x de => α.app x (de.1, Fin.cons (de.1 0) de.2)
    naturality := by
      intro _ _ _ _ f g x y i w e de
      rw [α.naturality]
      refine congrArg _ (Prod.ext rfl ?_)
      exact Fin.comp_cons (D.map i w e) (de.1 0) de.2 }
  refine ⟨β, Form.ext ?_⟩
  rintro _ _ f x ⟨d,e⟩
  have hh : del (fun e => α.app x (d,e)) (Fin.cons (d 0) e) = 0 :=
    congr($(h).app x (d, Fin.cons (d 0) e))
  rw [del_cons, sub_eq_zero] at hh
  exact hh.symm

end Double

namespace Surface

open Double

abbrev bic (L : LineBundle (X.prod X)) (D : Decor X) :=
  B L (D.pull (Sch.prodFst ..)) (D.pull (Sch.prodSnd ..))

variable {L : LineBundle (X.prod X)} {D : Decor X} {p q : ℕ}

@[instance_reducible]
def diag (X : Sch R) : X ⟶ X.prod X :=
  Sch.prodLift (𝟙 X) (𝟙 X)

def restrict (α : bic L D p q) : B (L.pull (diag X)) D D p q :=
  α.pull (diag X)

def hin {X : Sch R} {L : LineBundle X} {D E : Decor X} :
    (p : ℕ) → B L D E p.pred q → B L D E p q
  | 0 => fun _ => 0
  | _+1 => H

theorem hhin {X : Sch R} {L : LineBundle X} {D E : Decor X} (p : ℕ)
    (α : B L D E p.pred q) : H (hin p α) = 0 := by
  cases p
  · exact hzero
  · exact hh α

def RowExact (L : LineBundle (X.prod X)) (D : Decor X) : Prop :=
  ∀ p q (α : bic L D p (q+1)), H α = 0 → ∃ β, hin p β = α

/-- Staircase: if killed by HV, then the restriction to the
diagonal is a horizontal coboundary modulo ker V. -/
theorem stairs (ex : RowExact L D) (α : bic L D p q)
    (h : H (V α) = 0) :
    ∃ β, V (hin p β) = V (restrict α) := by
  induction p generalizing q with
  | zero =>
    obtain ⟨_,h0⟩ := ex 0 q _ h
    refine ⟨0, vzero.trans ?_⟩
    exact congrArg restrict h0
  | succ p ih =>
    obtain ⟨γ,hγ⟩ := ex (p+1) q _ h
    change bic L D p (q+1) at γ
    change H γ = _ at hγ
    obtain ⟨t,ht⟩ := ih γ (by rw [hv,hγ,vv])
    obtain ⟨β,hβ⟩ := vexact (restrict γ - hin p t) (by rw [vsub, ht, sub_self])
    refine ⟨β, ?_⟩
    change V (H β) = _
    rw [← hv,hβ,hsub,hhin p t,sub_zero]
    exact congrArg restrict hγ

def forget {P : LineBundle X} (α : B P D D p 0) : C P D p where
  app x d := α.app x (d,Fin.elim0)
  naturality {_ _ _ _ _ _ _ _} i w e d :=
    (α.naturality i w e (d,Fin.elim0)).trans
      (congrArg _ (Prod.ext rfl (funext (fun n => Fin.elim0 n))))

theorem forget_hin {P : LineBundle X} (α : B P D D p.pred 0) :
    forget (hin p α) = δin p (forget α) := by
  cases p <;> rfl

theorem restrict_boundary (ex : RowExact L D) (α : bic L D p 0)
    (h : H α = 0) :
    forget (restrict α) ∈ boundaries p := by
  obtain ⟨β,hβ⟩ := stairs ex α (by rw [hv,h,vzero])
  have e : hin p β = restrict α :=
    sub_eq_zero.mp (vzero_injective _ (by rw [vsub,hβ,sub_self]))
  rw [← e, forget_hin, ← range_δin]
  exact ⟨_,rfl⟩

/-- Vanishing by passage to the product then diagonal restriction. -/
theorem test {P : LineBundle X} {N : LineBundle (X.prod X)}
    (ex : RowExact (P.pull (Sch.prodFst ..) * N) D)
    (s : N.Section)
    (hs : ∀ {S} [CommRing S] {f : R →+* S} (x : X.pt f),
      ∃ b : (N.fiber (x,x)).Frame, s.app (x,x) = b.val) :
    Acyclic P D := by
  intro p α h
  let φ := Arr.mul (P.pull (Sch.prodFst X X)) s
  let β := φ.forms (α.pull (Sch.prodFst ..))
  have z : δ (D := D.pull (Sch.prodFst ..)) (n := p) β = 0 := by
    refine (φ.forms_δ (D := D.pull (Sch.prodFst X X)) (n := p)
      (α.pull (Sch.prodFst X X))).symm.trans ?_
    have : (δ α).pull (Sch.prodFst X X) = 0 := by rw [h]; rfl
    exact (congrArg φ.forms this).trans (map_zero _)
  let γ : bic (P.pull (Sch.prodFst ..) * N) D p 0 := {
    app := fun x de => β.app x de.1
    naturality := fun i w e de => β.naturality i w e de.1 }
  have b := restrict_boundary ex γ (Form.ext fun x de => congr($(z).app x de.1))
  have hiso : (Arr.mul P (s.pull (diag X))).IsIso :=
    fun x => Arr.mul_bijective _ _ _ (hs x)
  exact Arr.IsIso.reflect hiso α b

end Surface

namespace Decor

variable {D E : Decor X}

@[instance_reducible]
def prod (D E : Decor X) :=
  (D.pull (Sch.prodFst X X)).pair (E.pull (Sch.prodSnd X X))

theorem sends_prod {x : (X.prod X).pt f} {y : (X.prod X).pt g}
    {d : (prod D E).obj x} {e : (prod D E).obj y} {i : S →+* T} :
    Sends x d y e i ↔
      Sends (D := D) x.1 d.1 y.1 e.1 i ∧ Sends (D := E) x.2 d.2 y.2 e.2 i :=
  ⟨fun s =>
    ⟨⟨s.base, congrArg Prod.fst s.point, congrArg Prod.fst s.dec⟩,
      ⟨s.base, congrArg Prod.snd s.point, congrArg Prod.snd s.dec⟩⟩,
   fun ⟨s,t⟩ => ⟨s.base, Prod.ext s.point t.point, Prod.ext s.dec t.dec⟩⟩

theorem universal_prod {y : X.pt f} {e : E.obj y}
    (b : E.Universal y e) {i : S →+* T}
    {x : (X.bc f).pt i} {d : (D.bc f).obj x}
    (a : (D.bc f).Universal x d)
    {z : X.pt (i.comp f)} {w : E.obj z} (s : Sends y e z w i) :
    (prod D E).Universal (f := i.comp f) (x,z) (d,w) := by
  rintro U _ h ⟨u,v⟩ ⟨d',w'⟩
  obtain ⟨j,t⟩ := (b v w').exists
  have := t.base
  subst h
  obtain ⟨k,p⟩ := (a (g := j) u d').exists
  obtain ⟨pk,px⟩ := sends_bc.mp p
  subst j
  refine ⟨k,sends_prod.mpr ⟨px,s.cancel t⟩,fun k' h => ?_⟩
  obtain ⟨p',t'⟩ := sends_prod.mp h
  exact a.ext (sends_bc.mpr ⟨b.ext (s.trans t') t,p'⟩) p

end Decor

namespace Surface

open Double Decor
variable {L : LineBundle (X.prod X)} {D : Decor X} {p q : ℕ}

def fiber (L : LineBundle (X.prod X)) (y : Param (X.bc f)) : LineBundle (X.bc f) :=
  (L.bc f).pull (atSecond _ y)

/-- Evaluate at a decorated y to get cochains in x over the new base. -/
def curry (y : X.pt f) (e : (D.tuple q).obj y) (α : bic L D p q) :
    C (fiber L (param y)) (D.bc f) p where
  app {_} _ {i} x d :=
    α.app (f := i.comp f) (x, X.map i rfl y)
      (d,(D.tuple q).map i rfl rfl e)
  naturality := by
    intro T U _ _ i j x x' k w hx d
    subst j
    have hy : (X.prod X).map k (right_whisker f (show k.comp i = _ from rfl))
        (x,X.map i rfl y) = (x',X.map (k.comp i) rfl y) :=
      Prod.ext hx (X.map_map i rfl k rfl y)
    refine (α.naturality k _ hy (d,(D.tuple q).map i rfl rfl e)).trans ?_
    exact congrArg _ (Prod.ext rfl ((D.tuple q).map_map i rfl rfl k _
      (X.map_map i rfl k rfl y) e))

/-- For a universal y with q decorations, such evaluation identifies a whole row. -/
theorem curry_bijective (probe : D.Probe)
    {y : X.pt f} {e : (D.tuple q).obj y} (b : (D.tuple q).Universal y e) :
    Function.Bijective (curry (L := L) (p := p) y e) := by
  obtain ⟨T,_,_,x,d,a⟩ := (probe.bc f).representable p
  have ha := a.bijective (fiber L (param y))
  let i := algebraMap S T
  have hb := Universal.bijective (universal_prod b (D := D.tuple (p+1)) a
    (z := X.map i rfl y) (w := (D.tuple q).map i rfl rfl e) ⟨rfl,rfl,rfl⟩) L
  exact (Function.Bijective.of_comp_iff' ha _).mp hb

end Surface

/-- Probe with noetherian Čech nerve. -/
structure Decor.Noeth (D : Decor X) : Prop where
  full : D.Full
  model (q : ℕ) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S)
      (y : X.pt (algebraMap R S)) (e : (D.tuple (q+1)).obj y),
      IsNoetherianRing S ∧ (D.tuple (q+1)).Universal y e

theorem Decor.Noeth.probe {D : Decor X} (h : D.Noeth) : D.Probe where
  full := h.full
  representable q := by
    obtain ⟨S,_,_,y,e,_,b⟩ := h.model q
    exact ⟨_,_,_,_,_,b⟩

namespace Surface

variable {K : Type} [Field K] {G : GS K}

theorem row_exact {L : LineBundle (G.space.prod G.space)} {D : Decor G.space}
    (hp : D.Noeth)
    (h : ∀ {F : Type} [Field F] (i : K →+* F) (y : Param (G.space.bc i)),
      (G.bc i).Primitive (fiber L y).cl ∧ Subsingleton (fiber L y).Section) :
    RowExact L D := by
  intro p q α hα
  obtain ⟨S,_,_,y,e,_,b⟩ := hp.model q
  have t := acyclic_primitive_family hp.probe _ (fiber L (param y))
    (fun F _ i => h (i.comp (algebraMap K S)) ((param y).bc i))
    (curry y e α) (by
    change curry y e (Double.H α) = _
    rw [hα]
    rfl)
  rw [← range_δin] at t
  obtain ⟨v,hv⟩ := t
  obtain ⟨β,rfl⟩ := (curry_bijective hp.probe b).surjective v
  refine ⟨β,(curry_bijective hp.probe b).injective ?_⟩
  cases p <;> exact hv

open GS.Var

/-- Vanishing for P if each twist by translated L has no
nonzero sections and is primitive. -/
theorem vanish {D : Decor G.space}
    (P L : LineBundle G.space) (hp : D.Noeth)
    {ι : Type} (s : ι → L.Section) (genL : L.Generated s)
    (h : ∀ {F : Type} [Field F] (i : K →+* F) (y : (G.bc i).Var (Sch.trivial F)),
      let N := P.bc i * (L.bc i).pull
        (gen (G.bc i) - precomp (discard _) y).mor
      (G.bc i).Primitive N.cl ∧ Subsingleton N.Section) :
    Acyclic P D := by
  let z : G.pt (.id K) := 0
  let b : (L.fiber (f := .id K) z).Frame := Classical.ofNonempty
  have top : (L.evalSection z).range = ⊤ := by
    refine top_unique ?_
    rw [← genL z, Submodule.span_le]
    rintro _ ⟨i,rfl⟩; exact ⟨s i,rfl⟩
  obtain ⟨t,ht⟩ := LinearMap.range_eq_top.mp top b.val
  let sub := (fst G G.space - snd G.space G).mor
  intro n α
  refine test (P := P) (N := L.pull sub)
    (row_exact hp (fun i y => h i (ofMor y))) (t.pull sub) ?_ α
  intro S _ f x
  change G.pt f at x
  exact frame_of_param t ⟨b,ht⟩ (y := sub.app f (x,x)) (by
    change G.map f f.comp_id 0 = (x : G.pt f) - x
    rw [map_zero, sub_self])

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT
