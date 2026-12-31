module

public import OAI.NumberTheory.Langlands.AG.Net.Elem
import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.Change
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Fluid of modules

A Pool with no restriction on objects. Descent is ordinary
quasi-coherent module descent for a covering sieve.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid

namespace Net
variable {k : Type} [CommRing k] {A B C D : CommAlgCat.{0} k}
variable {M : ModuleCat.{0} A} {N : ModuleCat.{0} B} {P : ModuleCat.{0} C}

structure Semi (M : ModuleCat.{0} A) (N : ModuleCat.{0} B) where
  base : A ⟶ B
  lin : M →ₛₗ[ring base] N

lemma Semi.ext {f g : Semi M N} (e : f.base = g.base) (h : ∀ x, f.lin x = g.lin x) :
    f = g := by
  cases f; cases g; cases e
  exact congrArg _ (LinearMap.ext h)

def Semi.trans (f : Semi M N) (g : Semi N P) : Semi M P :=
  have : RingHomCompTriple (ring f.base) (ring g.base) (ring (f.base ≫ g.base)) := ⟨rfl⟩
  ⟨f.base ≫ g.base, g.lin.comp f.lin⟩

abbrev modules (k : Type) [CommRing k] : Fluid k where
  obj A := ModuleCat.{0} A
  hom M N := Semi M N
  id _ := ⟨𝟙 _, LinearMap.id⟩
  comp := Semi.trans
  id_comp _ := Semi.ext (Category.id_comp _) fun _ => rfl
  comp_id _ := Semi.ext (Category.comp_id _) fun _ => rfl
  assoc _ _ _ := Semi.ext (Category.assoc ..) fun _ => rfl
  base := Semi.base
  base_id _ := rfl
  base_comp _ _ := rfl

namespace Modules
variable {φ : A ⟶ B}

def run (f : (modules k).hom M N) : M → N := f.lin

/-- Semilinear map with specified base, definitionally the same underlying function. -/
def sl (f : (modules k).hom M N) (e : ⌊f⌋ₐ = φ) : M →ₛₗ[ring φ] N where
  toFun := f.lin
  map_add' := f.lin.map_add
  map_smul' := by cases e; exact f.lin.map_smul'

lemma ext {f g : (modules k).hom M N} (e : ⌊f⌋ₐ = ⌊g⌋ₐ) (h : ∀ x, run f x = run g x) :
    f = g := Semi.ext e h

lemma cart {f : (modules k).hom M N} (h : IsBC f.lin) : Cart f where
  lift ψ g e := by
    have : RingHomCompTriple (ring f.base) (ring ψ) (ring g.base) :=
      ⟨congrArg ring e⟩
    obtain ⟨q, m⟩ := h.exists_liftₛₗ (ring ψ) g.lin
    exact ⟨⟨ψ, q⟩, rfl, Semi.ext e m⟩
  ext := by
    rintro _ _ ⟨_, g⟩ ⟨_, g'⟩ e r
    cases e
    refine congrArg _ (h.ext fun x => ?_)
    exact congrArg (fun t => run t x) r

lemma bc {f : (modules k).hom M N} (h : Cart f) : IsBC f.lin := by
  intro P _ _ q
  let g : (modules k).hom M (ModuleCat.of B P) := ⟨_, q⟩
  obtain ⟨t, e, r⟩ := h.lift (𝟙 _) g (Category.comp_id _)
  refine ⟨sl t e, fun x => congrArg (fun s => run s x) r, ?_⟩
  intro y hy
  let u : (modules k).hom N (ModuleCat.of B P) := ⟨𝟙 _, y⟩
  have ru : f ≫ₐ u = g := ext (Category.comp_id _) hy
  exact LinearMap.ext fun x => congrArg (fun s => run s x) (h.ext e.symm (ru.trans r.symm))

lemma sl_bc {f : (modules k).hom M N} (h : Cart f) (e : ⌊f⌋ₐ = φ) : IsBC (sl f e) := by
  cases e; exact bc h

instance : Moves (modules k) where
  move M φ :=
    ⟨ModuleCat.of _ (Change (ring φ) M), ⟨φ, _⟩, rfl, cart (isBC_toChange (ring φ) M)⟩

open Space QC

private lemma descent (p : Flood (modules k) A)
    (cover : FLocal A p.dom)
    (cosieve : ∀ {B C} {φ : A ⟶ B}, p.dom φ → ∀ ψ : B ⟶ C, p.dom (φ ≫ ψ))
    (cp : ∀ {B C} {φ : A ⟶ B} {ω : A ⟶ C} (ψ : B ⟶ C) (e : φ ≫ ψ = ω)
      h i, Cart (p.map ψ e h i)) :
    ∃ M, Nonempty (p.Source M) := by
  have id {B} (φ : A ⟶ B) (h : p.dom φ) :
      p.map _ (Category.comp_id φ) h h = (modules k).id _ := by
    apply (cp _ (Category.comp_id φ) h h).ext
    · exact p.base ..
    · rw [comp_id, p.comp]
      congr 1
  let s : Subsp (Spec A) := ⟨p.dom, fun ψ _ h => cosieve h ψ⟩
  let m {B C} {x : s.space B} {y : s.space C} (ψ : B ⟶ C) (e : s.space.map ψ x = y) :=
    p.map ψ (congrArg Subtype.val e) x.property y.property
  let q {B C} {x : s.space B} {y : s.space C} (ψ : B ⟶ C) (e : s.space.map ψ x = y) :=
    sl (m ψ e) (p.base ..)
  let Q : QC s.space := {
    obj x := p.obj x.val x.property
    map ψ e := q ψ e
    map_add' ψ e := (q ψ e).map_add
    map_smul' ψ e := (q ψ e).map_smul'
    map_id x v := congrArg (fun t => run t v) (id x.val x.property)
    map_map ψ ζ e d v := congrArg (fun t => run t v)
      (p.comp ψ ζ (congrArg Subtype.val e) (congrArg Subtype.val d) _ _ _)
    isBC' _ _ := sl_bc (cp ..) (p.base ..) }
  have hs : FpqcSurj s.ι := fun _ φ =>
    (cover.base φ).mono fun _ h => ⟨⟨_, h⟩, rfl⟩
  have := hs.pull_isEquivalence (fun _ _ _ e =>
    .of_forall fun _ => congrArg _ (Subtype.ext e))
  let N := (pull s.ι).objPreimage Q
  let f : (pull s.ι).obj N ≅ Q := (pull s.ι).objObjPreimageIso Q
  let a {B} (φ : A ⟶ B) (h : p.dom φ) :
      N.obj (𝟙 A) →ₛₗ[ring φ] p.obj φ h :=
    (f.hom.appL ⟨φ, h⟩).comp (N.mapL φ (Category.id_comp φ))
  refine ⟨N.obj (𝟙 A), ⟨⟨fun φ h => ⟨φ, a φ h⟩, fun _ _ => rfl, ?_, ?_⟩⟩⟩
  · intro B φ h
    exact cart ((IsBC.bijective_iff.mpr (f.hom.app_bijective ⟨φ, h⟩)).comp (N.isBC ..))
  · rintro B C φ _ ψ rfl h i
    refine ext ((base_comp ..).trans (congrArg (φ ≫ ·) (p.base ..))) fun v => ?_
    let e := Category.id_comp φ
    exact (f.hom.naturality ψ (x := ⟨φ, h⟩) rfl (N.map φ e v)).symm.trans
      (congrArg _ (N.map_map φ ψ e rfl v))

lemma exists_pool (k : Type) [CommRing k] :
    ∃ p : Pool (modules k), ∀ {A} (M : (modules k).obj A), p.ok M := by
  refine ⟨⟨fun _ => True, ?_, ?_, ?_, ?_, ?_⟩, fun _ => trivial⟩
  · intro A B M _ φ
    obtain ⟨_, _, rfl, c⟩ := Moves.move M φ
    exact ⟨_, _, rfl, c, trivial⟩
  · intro A p h s _ c
    obtain ⟨x, e⟩ := descent p h s c
    exact ⟨x, trivial, e⟩
  · intro A B M N f g _ h s
    refine ext h fun x => eq_local (A := B) (s.mono ?_)
    intro C ψ d ff
    obtain ⟨P, u, rfl, c, e⟩ := d ff
    exact ⟨P, u.lin, bc c, congrArg (fun t => run t x) e⟩
  · intro A B M N _ φ c z b a bb ba cb s
    let u i := sl (b i) (bb i)
    let v i := sl (a i) (ba i)
    have bu i : IsBC (u i) := sl_bc (cb i) _
    have t (x : M) : ∃ y, ∀ i, u i y = v i x := by
      refine glue_elem c bu _ ?_
      intro i j D α β f g e
      obtain ⟨w, r, d, rfl, rfl, cr, cd, h⟩ :=
        overlap (cb i) (cb j) (a := α) (b := β) (by rw [bb, bb, e])
      exact ⟨w, r.lin, d.lin, bc cr, fun y => congrArg (fun t => run t y) h,
        congrArg (fun t => run t x) (s i j r d cr cd f g h)⟩
    choose q h using t
    let p : M →ₛₗ[ring φ] N := {
      toFun := q
      map_add' x y := eq_cover c bu fun i => by rw [map_add, h, h, h, map_add]
      map_smul' r x := eq_cover c bu fun i => by
        rw [h, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, h]; rfl }
    refine ⟨⟨φ, p⟩, rfl, fun i => ext ?_ fun x => h x i⟩
    rw [base_comp, bb, ba]
  · intro A B M N _ _ f s
    refine cart (IsBC.descend fun p => ?_)
    obtain ⟨_, _, q, rfl, ff, h⟩ := s.exists_flat p
    obtain ⟨P, b, rfl, c, d⟩ := h ff
    exact ⟨_, _, _, ff, ⟨q, rfl⟩, P, _, _, b.lin, bc c, bc d⟩

def pool (k : Type) [CommRing k] : Pool (modules k) :=
  (exists_pool k).choose

lemma ok (M : ModuleCat.{0} A) : (pool k).ok (A := A) M :=
  (exists_pool k).choose_spec _

end Modules
end Net
end OAI.NumberTheory.Langlands.AG
