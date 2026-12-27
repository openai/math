module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Tabletop.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Window

/-!
Comparing mixed rectangles by the loop action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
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

attribute [local instance] Abelian.hasFiniteBiproducts

variable [Length.Multiplicative C] [Finite I] (k : I ↪ A)

abbrev board : (I → Pole) ⥤ RawOver (t.S k) :=
  t.cert.supported.win (k := k) Set.Subset.rfl

@[instance_reducible]
def stripe := ofNet Pole.H (t.board k)

instance : Binary (t.stripe k) := binary_ofNet (t.cert.supported.win_law _)

/-- Matrix unit of the scalar system, supported. -/
def star : t.one k ≅ (t.stripe k).obj base := by
  let p := t.cert.supported
  let d := window_live (r := Pole.H) k (ref I)
  have hh : base ≤ window Pole.H k (ref I) := (window_base k).ge
  have he := p.iso_move (on_base _) d hh
    (inferInstanceAs (IsIso (t.rep.rect.map (eqToHom (window_base k).symm))))
  exact (p.one _).iso ≪≫ @asIso _ _ _ _ _ he

lemma star_eval {w} (h : IsLoop Pole.H w) :
    ((t.star k).hom ≫ h.eval (t.stripe k) ≫ (t.star k).inv).raw =
      Raw.scalar _ (t.rep.loop (h.enter_loop k)) := by
  let F := RawOver.forget (t.S k)
  let b := t.rep.rect.mapIso (eqToIso (window_base k))
  let a := F.mapIso (t.star k)
  have h0 : a.hom ≫ b.hom = t.rep.unit.hom := by
    change (t.rep.unit.hom ≫ b.inv) ≫ b.hom = _
    simp
  have hb : F.map (h.eval (t.stripe k)) ≫ b.hom =
      b.hom ≫ (h.enter_loop k).eval t.rep.rect := by
    rw [Valid.map_eval]
    exact eval_loop k t.rep.rect h
  change a.hom ≫ F.map (h.eval (t.stripe k)) ≫ a.inv = _
  erw [← Category.assoc, Iso.comp_inv_eq, ← cancel_mono b.hom, Category.assoc,
    hb, Category.assoc, h0, ← Category.assoc a.hom, h0]
  exact (t.rep.unit_loop _).symm

private lemma via_loop {U T : Type*} [Category* U] [Category* T]
    {x : U} {y z : T} (F : T ⥤ U)
    (a : x ⟶ F.obj y) (b : y ≅ z)
    (p : x ⟶ x) (q : z ⟶ z) (r : F.obj z ⟶ F.obj z)
    (h : p ≫ a = a ≫ F.map (b.hom ≫ q ≫ b.inv)) (e : F.map q = r) :
    p ≫ a ≫ F.map b.hom = (a ≫ F.map b.hom) ≫ r := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← F.map_comp]
  simp [e]

lemma has_compare (u : I → Label W) :
    ∃ e : box u ≅ (t.stripe k ⋙ t.run k u),
      e.hom.app base = (t.unit k u).hom ≫ (t.run k u).map (t.star k).hom := by
  refine exists_natIso (V := box u) (W := t.stripe k ⋙ t.run k u)
    (t.unit k u ≪≫ (t.run k u).mapIso (t.star k)) ?_
  intro w h
  have hw := t.run_loop k u h
    ((t.star k).hom ≫ h.eval (t.stripe k) ≫ (t.star k).inv)
    (by erw [t.star_eval k h]; rfl)
  exact via_loop (t.run k u) (t.unit k u).hom (t.star k) _ _ _ hw
    (Valid.map_eval ..)

def compare (u : I → Label W) : mix u ≅ (t.board k ⋙ t.run k u) :=
  let f : (I → Pole) ⥤ Box I Pole.H := @Monotone.functor _ _ _ _
    (fun p => ⟨p,Set.toFinite _⟩) (fun _ _ h => h)
  Functor.isoWhiskerLeft f (t.has_compare k u).choose

lemma compare_unit (u : I → Label W) :
    (t.compare k u).hom.app (ref I) = (t.unit k u).hom ≫ (t.run k u).map (t.star k).hom :=
  (t.has_compare k u).choose_spec

lemma compare_serve {u v : I → Label W} (h : u ≤ v) (p) :
    (t.compare k u).hom.app p ≫ (t.serveMap k h).app _ =
      mixTo h p ≫ (t.compare k v).hom.app p := by
  have he : (t.has_compare k u).choose.hom ≫ Functor.whiskerLeft _ (t.serveMap k h) =
      (Functor.whiskerLeft (poles I) (nextLabel h)) ≫ (t.has_compare k v).choose.hom := by
    apply ext_base
    erw [NatTrans.comp_app, (t.has_compare k u).choose_spec, NatTrans.comp_app,
      (t.has_compare k v).choose_spec, Functor.whiskerLeft_app, Category.assoc,
      (t.serveMap k h).naturality, ← Category.assoc, t.unit_serveMap k h, Category.assoc]
    rfl
  exact congrArg (fun a => a.app ⟨p,Set.toFinite _⟩) he

end Tabletop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
