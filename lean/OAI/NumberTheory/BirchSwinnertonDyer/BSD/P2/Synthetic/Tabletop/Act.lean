module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Cert

/-!
Realization of the support rings on subwire tensor products, with compatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
    [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

open Test Box Log
namespace Tabletop

variable {D : Type*} [Category* D] [Abelian D] [Length D]
variable [Length.Complete C] [SymmetricCategory C]
variable (t : Tabletop W f A D)

attribute [-simp] End.one_def End.mul_def
attribute [local instance] Abelian.hasFiniteBiproducts

variable [Finite I] (k : I ↪ A)

abbrev S := t.bench.M (Set.range k)

def findCoeff (a : t.S k) : End (power W I) :=
  ((t.bench.mem k _).mp a.property).choose

lemma keeps (a : t.S k) : Keeps (t.findCoeff k a) :=
  ((t.bench.mem k _).mp a.property).choose_spec.1

@[simp] lemma emb_find (a : t.S k) :
    (t.bench.view k).emb (t.findCoeff k a) = a.val :=
  ((t.bench.mem k _).mp a.property).choose_spec.2

def find : t.S k →+* End (power W I) where
  toFun := t.findCoeff k
  map_one' := t.bench.inj k (by simp)
  map_zero' := t.bench.inj k (by simp)
  map_mul' _ _ := t.bench.inj k (by simp)
  map_add' _ _ := t.bench.inj k (by simp)

variable (u : I → Label W)

def restrict (a : t.S k) : End (coeff u) := (t.keeps k a u).choose

@[reassoc] lemma restrict_inc (a : t.S k) :
    (t.restrict k u a).coeHom ≫ mixInc u (ref I) =
      mixInc u (ref I) ≫ (t.find k a).coeHom :=
  (t.keeps k a u).choose_spec.symm

def act : t.S k →+* End (coeff u) where
  toFun := t.restrict k u
  map_one' := End.coeHom_injective (by simp [← cancel_mono (mixInc u (ref I)),restrict_inc])
  map_zero' := End.coeHom_injective (by
    rw [← cancel_mono (mixInc u (ref I))]
    simp [restrict_inc])
  map_mul' _ _ := End.coeHom_injective (by
    rw [← cancel_mono (mixInc u (ref I))]
    simp [restrict_inc,restrict_inc_assoc])
  map_add' _ _ := End.coeHom_injective (by
    rw [← cancel_mono (mixInc u (ref I))]
    simp [restrict_inc])

@[reassoc] lemma act_inc (a : t.S k) :
    (t.act k u a).coeHom ≫ mixInc u (ref I) = mixInc u (ref I) ≫ (t.find k a).coeHom :=
  t.restrict_inc ..

abbrev one := t.bench.M.one (Set.range k)

abbrev mat (X : RawOver (t.S k)) := Raw.frame (t.act k u) ((RawOver.restrict _).obj X)
abbrev run := RawOver.restrict _ ⋙ Raw.realize (t.act k u)

def unit : coeff u ≅ (t.run k u).obj (t.one k) :=
  (t.mat k u (t.one k)).unitIso.symm

lemma run_loop [Length.Multiplicative C] {w} (h : IsLoop Pole.H w)
    (a : t.one k ⟶ t.one k) (e : a.raw.matrix () () = t.rep.loop (h.enter_loop k)) :
    h.eval (box u) ≫ (t.unit k u).hom = (t.unit k u).hom ≫ (t.run k u).map a := by
  erw [← cancel_mono (t.unit k u).inv, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  let r : t.S k := ((RawOver.restrict _).map a).matrix () ()
  have ha : (t.unit k u).hom ≫ (t.run k u).map a ≫ (t.unit k u).inv =
      (t.act k u r).coeHom := Raw.Frame.incl_map_proj ..
  obtain ⟨x,hx,g⟩ := t.local_loop k h
  have hf : t.find k r = x := t.bench.inj k ((t.emb_find k r).trans (e.trans hx.symm))
  erw [ha, ← cancel_mono (mixInc u (ref I)), act_inc, hf]
  exact (g u).symm

variable {u} {v w : I → Label W}

lemma intertwine (h : u ≤ v) (a : t.S k) :
    (t.act k u a).coeHom ≫ mixTo h (ref I) = mixTo h (ref I) ≫ (t.act k v a).coeHom := by
  rw [← cancel_mono (mixInc v (ref I))]
  simp [act_inc]

def serveMap (h : u ≤ v) : t.run k u ⟶ t.run k v :=
  Functor.whiskerLeft _ (Raw.Frame.natTrans _ _ _ (t.intertwine k h))

lemma unit_serveMap (h : u ≤ v) :
    (t.unit k u).hom ≫ (t.serveMap k h).app _ = mixTo h (ref I) ≫ (t.unit k v).hom :=
  Raw.Frame.incl_transport (t.mat k u _) (t.mat k v (t.one k)) _
    (fun _ _ => t.intertwine k h _) ()

abbrev proj (u) (X : RawOver (t.S k)) (i : X.raw.shape) :
    (t.run k u).obj X ⟶ coeff u :=
  (t.mat k u X).proj i

@[reassoc] lemma serve_proj (h : u ≤ v) (X) (i) :
    (t.serveMap k h).app X ≫ t.proj k v X i = t.proj k u X i ≫ mixTo h (ref I) :=
  Raw.Frame.transport_proj (t.mat k u X) (t.mat k v X) _
    (fun _ _ => t.intertwine k h _) i

lemma extOn {Y : C} {X} {f g : Y ⟶ (t.run k u).obj X}
    (h : ∀ i, f ≫ t.proj k u X i ≫ mixInc u _ = g ≫ t.proj k u X i ≫ mixInc u _) :
    f = g :=
  (t.mat k u X).proj_ext fun i => by
    rw [← cancel_mono (mixInc u (ref I))]
    rw [Category.assoc,Category.assoc]
    exact h i

lemma serve_id (u) (X) : (t.serveMap k (le_refl u)).app X = 𝟙 _ :=
  t.extOn k (fun _ => by simp [serve_proj_assoc])

lemma serve_comp (h : u ≤ v) (g : v ≤ w) (X) :
    (t.serveMap k h).app X ≫ (t.serveMap k g).app X = (t.serveMap k (h.trans g)).app X :=
  t.extOn k (fun _ => by simp [serve_proj_assoc])

lemma serve_mono (h : u ≤ v) (X) : Mono ((t.serveMap k h).app X) where
  right_cancellation {Y} f g e := t.extOn k fun i => by
    have := congrArg (· ≫ t.proj k v X i ≫ mixInc v _) e
    simpa [serve_proj_assoc] using this

end Tabletop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
