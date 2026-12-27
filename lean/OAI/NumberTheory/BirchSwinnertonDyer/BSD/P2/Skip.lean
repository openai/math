module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Same

/-!
# Maps after functors

A small convenience for composing and comparing maps over functors between
categories, when we have strict functor identities. In particular we can
rewrite comparison equations associatively without tracking transports of
the composite functors. A transaction yields a Skip over its functor for
each section.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open P2 SharedCat

open CategoryTheory

variable {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
variable {X : C} {Y : D} {Z : E} {W : B}

/-- A map after application of a functor. -/
structure Skip (X : C) (Y : D) where
  base : C ⥤ D
  app : base.obj X ⟶ Y

namespace Skip

def seq (u : Skip X Y) (v : Skip Y Z) : Skip X Z :=
  ⟨u.base ⋙ v.base, v.base.map u.app ≫ v.app⟩

scoped infixr:80 " ≫ₛ " => Skip.seq

variable {F : C ⥤ D}

lemma mk_inj {f g : F.obj X ⟶ Y} :
    mk F f = mk F g ↔ f = g := by
  simp only [mk.injEq,heq_eq_eq,true_and]


abbrev Tight (u : Skip X Y) := IsIso u.app

/-- Exhibit a skip over a specific functor. -/
def over (u : Skip X Y) (e : u.base = F) : F.obj X ⟶ Y :=
  (eqToHom e.symm).app X ≫ u.app

lemma over_rfl (u : Skip X Y) : u.over rfl = u.app := Category.id_comp _

lemma mk_over (u : Skip X Y) (e : u.base = F) : mk F (u.over e) = u := by
  subst F; rw [over_rfl]

def overIso (u : Skip X Y) (e : u.base = F) (h : u.Tight) : F.obj X ≅ Y :=
  have : IsIso (u.over e) := by unfold over; infer_instance
  asIso (u.over e)


variable (u : Skip X Y) (v : Skip Y Z) (w : Skip Z W)

@[simp] lemma seq_base : (u ≫ₛ v).base = u.base ⋙ v.base := rfl

lemma seq_app : (u ≫ₛ v).app = v.base.map u.app ≫ v.app := rfl

lemma Tight.seq {u : Skip X Y} {v : Skip Y Z} (hu : u.Tight) (hv : v.Tight) : (u ≫ₛ v).Tight := by
  change IsIso (v.base.map u.app ≫ v.app); infer_instance

lemma assoc : (u ≫ₛ v) ≫ₛ w = u ≫ₛ v ≫ₛ w :=
  mk_inj.mpr (w.base.map_comp_assoc (v.base.map u.app) v.app _)

lemma paste {a b : Skip Y Z} (h : a = b) :
    u ≫ₛ a ≫ₛ w = u ≫ₛ b ≫ₛ w := by rw [h]


variable {u v}

lemma reassoc {B' : Type*} [Category* B'] {T : B'} {s : Skip X T} {t : Skip T Z}
    (h : u ≫ₛ v = s ≫ₛ t) (w : Skip Z W) :
    u ≫ₛ v ≫ₛ w = s ≫ₛ t ≫ₛ w := by rw [← assoc,h,assoc]

lemma reassoc' {s : Skip X Z}
    (h : u ≫ₛ v = s) (w : Skip Z W) :
    u ≫ₛ v ≫ₛ w = s ≫ₛ w := by rw [← assoc,h]


lemma Tight.cancel (hu : u.Tight) {v' : Skip Y Z} (e : v.base = v'.base)
    (h : u ≫ₛ v = u ≫ₛ v') :
    v = v' := by
  rcases v with ⟨G,g⟩; rcases v' with ⟨G',g'⟩
  cases e
  exact mk_inj.mpr ((cancel_epi (G.map u.app)).mp ((mk_inj (F := u.base ⋙ G)).mp h))

lemma Tight.injective (hu : u.Tight) {G : D ⥤ E}
    {g g' : G.obj Y ⟶ Z} (h : u ≫ₛ mk G g = u ≫ₛ mk G g') :
    g = g' := mk_inj.mp (hu.cancel rfl h)


variable {X' X'' : C} {Y' : D}

/-- Include a local morphism. -/
abbrev here (f : X ⟶ X') : Skip X X' := mk (𝟭 C) f

lemma here_comp (f : X ⟶ X') (g : X' ⟶ X'') :
    here (f ≫ g) = here f ≫ₛ here g := rfl

lemma here_inj {f g : X ⟶ X'} : here f = here g ↔ f = g := mk_inj


@[simp] lemma id_seq (u : Skip X Y) : here (𝟙 _) ≫ₛ u = u :=
  mk_inj.mpr ((congrArg (· ≫ u.app) (u.base.map_id X)).trans (Category.id_comp _))

@[simp] lemma seq_id (u : Skip X Y) : u ≫ₛ here (𝟙 _) = u :=
  mk_inj.mpr (Category.comp_id u.app)

lemma square_iff {f : X ⟶ X'} {g : Y ⟶ Y'} {a : F.obj X ⟶ Y} {b : F.obj X' ⟶ Y'} :
    here f ≫ₛ mk F b = mk F a ≫ₛ here g ↔ F.map f ≫ b = a ≫ g := mk_inj

lemma Tight.injective_here (hu : u.Tight) {g g' : Y ⟶ Y'} (h : u ≫ₛ here g = u ≫ₛ here g') :
    g = g' := hu.injective h

lemma cancel_iso {u' : Skip X Y} (e : Y ≅ Y')
    (h : u ≫ₛ here e.hom = u' ≫ₛ here e.hom) : u = u' := by
  simpa only [← here_comp,e.hom_inv_id,seq_id] using reassoc h (here e.inv)


/-- Factor the composite through a tight skip. -/
lemma Tight.factor (hu : u.Tight) (s : Skip X Z) (hs : s.Tight)
    {G : D ⥤ E} (e : u.base ⋙ G = s.base) :
    ∃ f : G.obj Y ≅ Z, u ≫ₛ mk G f.hom = s := by
  let a := s.overIso e.symm hs
  refine ⟨(asIso (G.map u.app)).symm ≪≫ a, ?_⟩
  exact ((mk_inj (F := u.base ⋙ G)).mpr ((asIso (G.map u.app)).hom_inv_id_assoc a.hom)).trans
    (s.mk_over e.symm)

end Skip

namespace Txn
open Skip

variable [Abelian C] [Abelian D] [Abelian E]
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {F F' : C ⥤ D} {G : D ⥤ E}
variable {τ τ' : TMap T U} {σ : TMap U V}
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
variable {x : T} {y : U} {z : V}
variable (S : Txn F τ X Y)

/-- Section comparison at a specified target twist. -/
def appTo (e : τ x = y) : F.obj ((Γ X).obj x) ≅ (Γ Y).obj y :=
  S.app x ≪≫ (Γ Y).mapIso (eqToIso e)

lemma appTo_hom (e : τ x = y) :
    (S.appTo e).hom = (S.app x).hom ≫ (Γ Y).map (eqToHom e) := rfl

@[simp] lemma appTo_rfl : S.appTo (x := x) rfl = S.app x := by
  ext; simp [appTo_hom]

abbrev skip (e : τ x = y) : Skip ((Γ X).obj x) ((Γ Y).obj y) :=
  ⟨F,(S.appTo e).hom⟩

lemma tight_skip (e : τ x = y) : (S.skip e).Tight :=
  inferInstanceAs (IsIso (S.appTo e).hom)


lemma skip_rfl : S.skip (x := x) rfl = ⟨F,(S.app x).hom⟩ := by
  unfold skip; rw [appTo_rfl]

lemma skip_id (X : Sh I T C) (x : T) : (id X).skip (x := x) rfl = here (𝟙 _) := by
  rw [skip_rfl]; rfl

lemma skip_trans (R : Txn G σ Y Z) (e : τ x = y) (f : σ y = z) :
    S.skip e ≫ₛ R.skip f =
      (S.trans R).skip (show (τ.trans σ) x = z from (congrArg σ e).trans f) := by
  subst y z
  rw [skip_rfl,skip_rfl]
  exact ((S.trans R).skip_rfl (x := x)).symm

lemma Same.skip {S : Txn F τ X Y} {S' : Txn F' τ' X Y} (h : S.Same S')
    (e : τ x = y) (f : τ' x = y) : S.skip e = S'.skip f := by cases h; rfl

end Txn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
