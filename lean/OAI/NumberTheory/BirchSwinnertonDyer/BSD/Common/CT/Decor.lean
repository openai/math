module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.LineSection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineLoc

/-!
# Decorated test points

We use Čech cochains with respect to a "cover" specified by auxiliary parameters
(decorations). There needn't be any topology in play. A degree `p` cochain assigns a fiber element to a test point
with `p + 1` decorations, naturally in the test ring.
Here we set up decorations and objects `Form`, with representability, evaluation
and base change.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT

open CategoryTheory

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  {X Y Z : Sch R} {f : R →+* S} {g : R →+* T} {h : R →+* U}

/-- A decoration that each test point of X can wear. Kept as a relative
functor (rather than a map of schemes) for pointwise calculations in
Čech cochains; we will only need decorations representable by affine schemes. -/
structure Decor (X : Sch R) where
  obj {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) : Type
  map {S T : Type} [CommRing S] [CommRing T]
    {f : R →+* S} {g : R →+* T} {x : X.pt f} {y : X.pt g}
    (i : S →+* T) (w : i.comp f = g) (e : X.map i w x = y) : obj x → obj y
  map_id {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) (d : obj x) :
    map (.id S) rfl (X.map_id x) d = d
  map_map {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
    {f : R →+* S} {g : R →+* T} {h : R →+* U}
    {x : X.pt f} {y : X.pt g} {z : X.pt h}
    (i : S →+* T) (w : i.comp f = g) (e : X.map i w x = y)
    (j : T →+* U) (v : j.comp g = h) (k : X.map j v y = z)
    (d : obj x) : map j v k (map i w e d) =
      map (j.comp i) (ringHom_triangle w v) (point_triangle e k) d

namespace Decor

variable (D E : Decor X)

/-- Every point admits a decoration. -/
def Full : Prop := ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f), Nonempty (D.obj x)

@[instance_reducible]
def bc (f : R →+* S) : Decor (X.bc f) where
  obj := D.obj
  map i w e := D.map i (right_whisker f w) e
  map_id _ := D.map_id _
  map_map i _ e j _ k := D.map_map i _ e j _ k

@[instance_reducible]
def pull (u : Y ⟶ X) : Decor Y where
  obj x := D.obj (u.app _ x)
  map i w e := D.map i w (point_naturality u e)
  map_id _ := D.map_id _
  map_map i w e j v k := D.map_map i w (point_naturality u e) j v (point_naturality u k)

@[instance_reducible]
def pair : Decor X where
  obj x := D.obj x × E.obj x
  map i w e d := (D.map i w e d.1, E.map i w e d.2)
  map_id x d := Prod.ext (D.map_id x d.1) (E.map_id x d.2)
  map_map i w e j v k d :=
    Prod.ext (D.map_map i w e j v k d.1) (E.map_map i w e j v k d.2)

@[instance_reducible]
def tuple (p : ℕ) : Decor X where
  obj x := Fin p → D.obj x
  map i w e d n := D.map i w e (d n)
  map_id x d := funext fun n => D.map_id x (d n)
  map_map i w e j v k d := funext fun n => D.map_map i w e j v k (d n)

structure Hom where
  app {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) : D.obj x → E.obj x
  naturality {S T : Type} [CommRing S] [CommRing T]
    {f : R →+* S} {g : R →+* T} {x : X.pt f} {y : X.pt g}
    (i : S →+* T) (w : i.comp f = g) (e : X.map i w x = y) (d : D.obj x) :
      E.map i w e (app x d) = app y (D.map i w e d)

@[instance_reducible]
def refl : D.Hom D := ⟨fun _ => id, fun _ _ _ _ => rfl⟩

variable {D E}

@[instance_reducible]
def Hom.bc (u : D.Hom E) (f : R →+* S) : (D.bc f).Hom (E.bc f) :=
  ⟨u.app, fun i w e => u.naturality i (right_whisker f w) e⟩

@[instance_reducible]
def Hom.tuple (u : D.Hom E) (p : ℕ) : (D.tuple p).Hom (E.tuple p) :=
  ⟨fun x d n => u.app x (d n), fun i w e d => funext fun n => u.naturality i w e (d n)⟩

end Decor

/-- A section of L depending also on a decoration of the input point. -/
structure Form (L : LineBundle X) (D : Decor X) where
  app {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) : D.obj x → L.fiber x
  naturality {S T : Type} [CommRing S] [CommRing T]
    {f : R →+* S} {g : R →+* T} {x : X.pt f} {y : X.pt g}
    (i : S →+* T) (w : i.comp f = g) (e : X.map i w x = y) (d : D.obj x) :
      L.map i w e (app x d) = app y (D.map i w e d)

namespace Form

variable {L M : LineBundle X} {D E : Decor X}
  (α β : Form L D) (x : X.pt f) (d : D.obj x)

@[ext] theorem ext
    {α β : Form L D}
    (H : ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) (d : D.obj x),
      α.app x d = β.app x d) : α = β := by
  cases α; cases β
  congr; funext S _ f x d; exact H x d

attribute [simp] naturality

instance : Zero (Form L D) := ⟨⟨fun _ _ => 0, by simp⟩⟩
instance : Add (Form L D) := ⟨fun a b => ⟨fun x d => a.app x d + b.app x d, by simp⟩⟩
instance : Neg (Form L D) := ⟨fun a => ⟨fun x d => -a.app x d, by simp⟩⟩
instance : Sub (Form L D) := ⟨fun a b => ⟨fun x d => a.app x d - b.app x d, by simp⟩⟩

instance : SMul R (Form L D) where
  smul r a :=
    { app := fun {_} _ {f} x d => f r • a.app x d
      naturality := fun i w e d => by simp; rw [← RingHom.comp_apply, w] }

@[simp] theorem zero_app : (0 : Form L D).app x d = 0 := rfl
@[simp] theorem add_app : (α + β).app x d = α.app x d + β.app x d := rfl
@[simp] theorem neg_app : (-α).app x d = -α.app x d := rfl
@[simp] theorem sub_app : (α - β).app x d = α.app x d - β.app x d := rfl
@[simp] theorem smul_app (r : R) : (r • α).app x d = f r • α.app x d := rfl

instance : AddCommGroup (Form L D) where
  add_assoc _ _ _ := ext fun _ _ => add_assoc ..
  zero_add _ := ext fun _ _ => zero_add _
  add_zero _ := ext fun _ _ => add_zero _
  add_comm _ _ := ext fun _ _ => add_comm ..
  neg_add_cancel _ := ext fun _ _ => neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ _ => sub_eq_add_neg ..
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module R (Form L D) where
  smul_zero _ := ext fun _ _ => smul_zero _
  zero_smul _ := ext fun _ _ => by simp
  one_smul _ := ext fun _ _ => by simp
  smul_add _ _ _ := ext fun _ _ => smul_add ..
  add_smul _ _ _ := ext fun _ _ => by simp [add_smul]
  mul_smul _ _ _ := ext fun _ _ => by simp [mul_smul]

@[instance_reducible]
def eval (L : LineBundle X) (D : Decor X) (x : X.pt f) (d : D.obj x) :
    Form L D →ₛₗ[f] L.fiber x :=
  { toFun := fun α => α.app x d
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp] theorem sum_app {ι : Type*} (s : Finset ι) (F : ι → Form L D) :
    (∑ i ∈ s, F i).app x d = ∑ i ∈ s, (F i).app x d :=
  map_sum (eval L D x d) ..

@[instance_reducible]
def bc (f : R →+* S) : Form (L.bc f) (D.bc f) :=
  ⟨α.app, fun i w e => α.naturality i (right_whisker f w) e⟩

@[instance_reducible]
def bcLinear (L : LineBundle X) (D : Decor X) (f : R →+* S) :
    Form L D →ₛₗ[f] Form (L.bc f) (D.bc f) :=
  { toFun := fun α => α.bc f
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

@[instance_reducible]
def pull (u : Y ⟶ X) : Form (L.pull u) (D.pull u) :=
  ⟨fun y => α.app (u.app _ y), fun i w e => α.naturality i w (point_naturality u e)⟩

@[instance_reducible]
def pre (u : E.Hom D) : Form L E where
  app x d := α.app x (u.app x d)
  naturality i w e d := by rw [naturality, u.naturality]

end Form

namespace Decor

variable {D E : Decor X} {x : X.pt f} {y : X.pt g} {z : X.pt h}
  {d : D.obj x} {e : D.obj y} {u : D.obj z}

structure Sends (x : X.pt f) (d : D.obj x) (y : X.pt g) (e : D.obj y)
    (i : S →+* T) : Prop where
  base : i.comp f = g
  point : X.map i base x = y
  dec : D.map i base point d = e

theorem Sends.refl (x : X.pt f) (d : D.obj x) : Sends x d x d (.id S) :=
  ⟨rfl, X.map_id x, D.map_id x d⟩

theorem Sends.trans {i : S →+* T} {j : T →+* U}
    (a : Sends x d y e i) (b : Sends y e z u j) : Sends x d z u (j.comp i) :=
  ⟨ringHom_triangle a.base b.base, point_triangle a.point b.point, by
    rw [← D.map_map i a.base a.point j b.base b.point, a.dec, b.dec]⟩

/-- A universal decorated point. -/
def Universal (D : Decor X) (x : X.pt f) (d : D.obj x) : Prop :=
  ∀ {T : Type} [CommRing T] {g : R →+* T} (y : X.pt g) (e : D.obj y), ∃! i, Sends x d y e i

theorem Universal.ext (a : D.Universal x d) {i j : S →+* T}
    (hi : Sends x d y e i) (hj : Sends x d y e j) : i = j :=
  (a y e).unique hi hj

theorem Universal.extend (a : D.Universal x d) (t : E.obj x) :
    ∃ F : D.Hom E, F.app x d = t := by
  choose i hi using fun {T} [CommRing T] {g : R →+* T} y e => (a (T := T) (g := g) y e).exists
  let m {T} [CommRing T] {g : R →+* T} (y : X.pt g) (e : D.obj y) : E.obj y :=
    E.map (i y e) (hi y e).base (hi y e).point t
  have hm {T} [CommRing T] {g : R →+* T} {y : X.pt g} {e : D.obj y}
      {j : S →+* T} (hj : Sends x d y e j) :
      m y e = E.map j hj.base hj.point t := by
    have eq := a.ext hj (hi y e)
    subst j; rfl
  refine ⟨⟨m, ?_⟩, (hm (Sends.refl x d)).trans (E.map_id _ _)⟩
  intro T U _ _ g h y z j w k e
  have b : Sends y e z (D.map j w k e) j := ⟨w,k,rfl⟩
  rw [hm ((hi y e).trans b), hm (hi y e), E.map_map]

theorem Sends.map_form {L : LineBundle X} (α : Form L D)
    {i : S →+* T} (a : Sends x d y e i) :
    L.map i a.base a.point (α.app x d) = α.app y e := by
  rw [α.naturality, a.dec]

theorem Universal.bijective (a : D.Universal x d) (L : LineBundle X) :
    Function.Bijective (Form.eval L D x d) := by
  constructor
  · intro α β he
    change α.app x d = β.app x d at he
    ext T _ g y e
    obtain ⟨i,hi⟩ := (a y e).exists
    rw [← hi.map_form α, ← hi.map_form β, he]
  · let E : Decor X := {
      obj := fun x => L.fiber x
      map := fun i w e => L.map i w e
      map_id := L.map_id
      map_map := L.map_map }
    intro t
    obtain ⟨F,hF⟩ := a.extend (E := E) t
    exact ⟨⟨F.app, F.naturality⟩, hF⟩

theorem Sends.cancel {i : S →+* T} {j : T →+* U}
    (a : Sends x d y e i) (b : Sends x d z u (j.comp i)) :
    Sends y e z u j := by
  have w : j.comp g = h := by rw [← a.base]; exact b.base
  have k : X.map j w y = z := by
    rw [← a.point, X.map_map, b.point]
  refine ⟨w,k,?_⟩
  rw [← a.dec, D.map_map, b.dec]

/-- Points with a decoration corepresented by an algebra. -/
def Representable (D : Decor X) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S)
    (x : X.pt (algebraMap R S)) (d : D.obj x), D.Universal x d

theorem sends_bc {i : S →+* T} {j : S →+* U} {m : T →+* U}
    {x : (X.bc f).pt i} {y : (X.bc f).pt j}
    {d : (D.bc f).obj x} {e : (D.bc f).obj y} :
    Sends x d y e m ↔ m.comp i = j ∧ Sends (D := D) x d y e m :=
  ⟨fun a => ⟨a.base, right_whisker f a.base, a.point, a.dec⟩, fun a => ⟨a.1,a.2.point,a.2.dec⟩⟩

open scoped TensorProduct
open Algebra.TensorProduct

theorem tensor_lift [Algebra R S] [Algebra R T]
    (i : S →+* U) (j : T →+* U)
    (w : j.comp (algebraMap R T) = i.comp (algebraMap R S)) :
    ∃ h : S ⊗[R] T →+* U, h.comp (algebraMap S _) = i ∧
      h.comp includeRight.toRingHom = j := by
  let := (i.comp (algebraMap R S)).toAlgebra
  let i' : S →ₐ[R] U := ⟨i, fun _ => rfl⟩
  let j' : T →ₐ[R] U := ⟨j, DFunLike.congr_fun w⟩
  have H : ∀ s t, Commute (i' s) (j' t) := fun _ _ => Commute.all ..
  exact ⟨(lift i' j' H).toRingHom, congrArg AlgHom.toRingHom (lift_comp_includeLeft i' j' H),
    congrArg AlgHom.toRingHom (lift_comp_includeRight i' j' H)⟩

theorem Universal.bc (S : Type) [CommRing S] [Algebra R S] [Algebra R T]
    {x : X.pt (algebraMap R T)} {d : D.obj x} (a : D.Universal x d) :
    ∃ (y : (X.bc (algebraMap R S)).pt (algebraMap S (S ⊗[R] T)))
      (e : (D.bc (algebraMap R S)).obj y),
      Sends x d y e includeRight.toRingHom ∧
      (D.bc (algebraMap R S)).Universal y e := by
  let f := algebraMap R S
  let j := algebraMap S (S ⊗[R] T)
  let i : T →+* S ⊗[R] T := includeRight.toRingHom
  have w : i.comp (algebraMap R T) = j.comp f :=
    includeRight.comp_algebraMap.trans (IsScalarTower.algebraMap_eq R S _)
  let y : (X.bc f).pt j := X.map i w x
  let e : (D.bc f).obj y := D.map i w rfl d
  have b : Sends x d y e i := ⟨w,rfl,rfl⟩
  refine ⟨y,e,b,?_⟩
  intro U _ h z u
  obtain ⟨m,bm⟩ := (a z u).exists
  obtain ⟨k,hk,hk'⟩ := tensor_lift h m bm.base
  have b' : Sends y e z u k := sends_bc.mpr ⟨hk, b.cancel (hk'.symm ▸ bm)⟩
  refine ⟨k,b',fun k' he => ?_⟩
  exact ringHom_ext (he.base.trans hk.symm)
    (a.ext (b.trans (sends_bc.mp he).2) (b.trans (sends_bc.mp b').2))

theorem Representable.bc (a : D.Representable) (f : R →+* S) :
    (D.bc f).Representable := by
  let := f.toAlgebra
  obtain ⟨T,_,_,x,d,h⟩ := a
  obtain ⟨y,e,_,b⟩ := h.bc S
  exact ⟨_,_,_,y,e,b⟩

end Decor

namespace Form
open scoped TensorProduct

variable [Algebra R T] {D : Decor X} {x : X.pt (algebraMap R T)} {d : D.obj x}

def evalEquiv (a : D.Universal x d) (L : LineBundle X)
    [Module R (L.fiber x)] [IsScalarTower R T (L.fiber x)] :
    Form L D ≃ₗ[R] L.fiber x :=
  LinearEquiv.ofBijective {
    toFun := eval L D x d
    map_add' := map_add _
    map_smul' := fun r α =>
      ((eval L D x d).map_smul' r α).trans (IsScalarTower.algebraMap_smul T r _)
  } (a.bijective L)

theorem flat (L : LineBundle X) (a : D.Universal x d) [Module.Flat R T] :
    Module.Flat R (Form L D) := by
  let := Module.compHom (L.fiber x) (algebraMap R T)
  have : IsScalarTower R T (L.fiber x) := .of_algebraMap_smul (fun _ _ => rfl)
  have := Module.Flat.trans R T (L.fiber x)
  exact Module.Flat.of_linearEquiv (evalEquiv a L)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Under representability, sections on decorated points commute with arbitrary base change. -/
theorem base_change (L : LineBundle X) (a : D.Representable)
    (S : Type) [CommRing S] [Algebra R S] :
    ∃ E : S ⊗[R] (Form L D) ≃ₗ[S]
      Form (L.bc (algebraMap R S)) (D.bc (algebraMap R S)),
      ∀ α, E (1 ⊗ₜ α) = α.bc (algebraMap R S) := by
  obtain ⟨T,_,_,x,d,h⟩ := a
  obtain ⟨y,e,k,h'⟩ := h.bc S
  let M := L.bc (algebraMap R S)
  let := Module.compHom (L.fiber x) (algebraMap R T)
  let := Module.compHom (M.fiber y) (algebraMap S (S ⊗[R] T))
  have : IsScalarTower R T (L.fiber x) := .of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower S (S ⊗[R] T) (M.fiber y) := .of_algebraMap_smul (fun _ _ => rfl)
  let p : LineMod.Trans (algebraMap T (S ⊗[R] T)) (L.fiber x) (M.fiber y) :=
    L.map _ k.base k.point
  refine ⟨LinearEquiv.baseChange R S _ _ (evalEquiv h L) ≪≫ₗ
    (Algebra.IsPushout.cancelBaseChange R S T (S ⊗[R] T) _).symm ≪≫ₗ
    p.baseEquiv.restrictScalars S ≪≫ₗ (evalEquiv h' M).symm, fun α => ?_⟩
  simp [← Algebra.TensorProduct.one_def]
  exact (evalEquiv h' M).symm_apply_eq.mpr (k.map_form α)

end Form

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT
