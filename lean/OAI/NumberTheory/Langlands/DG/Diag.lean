module

public import OAI.NumberTheory.Langlands.DG.Diagram

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

abbrev Diag (K : Shape) (D : DGCat) := (K ⤇ D).Obj

variable {K : Shape} {D : DGCat}

namespace DGCat.Obj

open Shape

/-- Vertex assignment. -/
abbrev ob (f : Diag K D) := f.obj

/-- Value on edge complex. -/
def on (f : Diag K D) {i j} : K.edge i j →ₗ[ℚ] D.hom (f.ob i) (f.ob j) :=
  val f.tau


variable (f : Diag K D)

theorem deg_on {i j} : OfDeg 1 (f.on (i := i) (j := j)) :=
  deg_co.mp f.deg

@[simp] theorem on_point (i) : f.on (K.point i) = 0 := f.point i

theorem on_d {i j} (a : K.edge i j) :
    (D.hom _ _).d (f.on a) + f.on ((K.edge i j).d a) +
      cross 1 f.tau f.tau i j (K.delta a) = 0 := by
  have e := congrArg (fun x => val x a) f.eqn
  dsimp only at e
  rw [map_add,LinearMap.add_apply,val_d f.deg,val_conv _ f.deg,sign_one,neg_smul,
    one_smul,sub_neg_eq_add,map_zero,LinearMap.zero_apply] at e
  exact e

end DGCat.Obj

namespace Diag

open Shape

theorem ext {f g : Diag K D} (h : f.ob = g.ob)
    (t : ∀ {i j} (a : K.edge i j), f.on a ≍ g.on a) : f = g := by
  obtain ⟨f,ft,_⟩ := f
  obtain ⟨g,gt,_⟩ := g
  cases show f = g from h
  cases show ft = gt from ext_co fun _ _ a => eq_of_heq (t a)
  rfl

variable {f g h : Diag K D}

/-- Forget the twist of a diagram-hom. -/
def co : (K ⤇ D).hom f g ≃ₗ[ℚ] K.Co D f.ob g.ob :=
  LinearEquiv.refl _ _

theorem deg_co_iff {x : (K ⤇ D).hom f g} {n} :
    Deg n (co x) ↔ Deg n x := Iff.rfl

theorem co_d {x : (K ⤇ D).hom f g} {n} (hx : Deg n x) :
    co (((K ⤇ D).hom f g).d x) =
      (K.Co D _ _).d (co x) + conv g.tau (co x) - sign n • conv (co x) f.tau :=
  DGCat.twistD_apply f.tw g.tw hx

theorem co_comp (y : (K ⤇ D).hom g h) (x : (K ⤇ D).hom f g) :
    co ((K ⤇ D).comp y x) = conv (co y) (co x) := rfl

theorem co_id (f : Diag K D) : co ((K ⤇ D).id f) = K.unitCo D f.ob := rfl

/-- Value of hom cochain. -/
def eval {i j} : (K ⤇ D).hom f g →ₗ[ℚ] K.edge i j →ₗ[ℚ] D.hom (f.ob i) (g.ob j) :=
  val ∘ₗ co.toLinearMap

theorem deg_eval {x : (K ⤇ D).hom f g} {n} (hx : Deg n x) {i j} :
    OfDeg n (eval (i := i) (j := j) x) :=
  deg_co.mp (deg_co_iff.mpr hx)

theorem hom_ext {x y : (K ⤇ D).hom f g}
    (t : ∀ {i j} (a : K.edge i j), eval x a = eval y a) : x = y :=
  co.injective (ext_co @t)

theorem hom_heq {f' g' : Diag K D}
    {x : (K ⤇ D).hom f g} {y : (K ⤇ D).hom f' g'}
    (hf : f = f') (hg : g = g')
    (t : ∀ {i j} (a : K.edge i j), eval x a ≍ eval y a) : x ≍ y := by
  subst f' g'
  exact heq_of_eq (hom_ext fun a => eq_of_heq (t a))

theorem eval_d {x : (K ⤇ D).hom f g} {n} (hx : Deg n x) {i j} (a : K.edge i j) :
    eval (((K ⤇ D).hom f g).d x) a =
      (D.hom _ _).d (eval x a) - sign n • eval x ((K.edge i j).d a)
        + cross n g.tau (co x) i j (K.delta a)
        - sign n • cross 1 (co x) f.tau i j (K.delta a) := by
  change val (co (((K ⤇ D).hom f g).d x)) a = _
  rw [co_d hx,map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    val_d (deg_co_iff.mpr hx),val_conv _ (deg_co_iff.mpr hx),val_conv _ f.deg]
  rfl

theorem eval_comp (y : (K ⤇ D).hom g h) {x : (K ⤇ D).hom f g} {n}
    (hx : Deg n x) {i j} (a : K.edge i j) :
    eval ((K ⤇ D).comp y x) a = cross n (co y) (co x) i j (K.delta a) :=
  val_conv (co y) (deg_co_iff.mpr hx) a

end Diag
end OAI.NumberTheory.Langlands.DG
