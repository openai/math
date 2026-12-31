module

public import OAI.NumberTheory.Langlands.AG.EQCFrob
public import OAI.NumberTheory.Langlands.AG.Wing.MittSpace

/-! # Moving only the projective coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

namespace Slip
variable {k : Type} [CommRing k] {X : Space k}
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] (n : ℕ)

def pow (R : Type) [CommRing R] [ZeroCast R p] : R →+* R := pfrob R p ^ n

lemma pow_apply {R : Type} [CommRing R] [ZeroCast R p] (x : R) :
    pow p n R x = x ^ (p ^ n) := by
  unfold pow
  induction n with
  | zero => simp only [pow_zero, pow_one]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ, pow_mul, ← ih]
    rfl

abbrev Test := restrictAlg (pow p n k)

def up (A : CommAlgCat.{0} k) : A ⟶ Test p n A :=
  ConcreteCategory.ofHom {
    toRingHom := pow p n A
    commutes' := fun a => by
      change pow p n A _ = algebraMap k A (pow p n k _)
      rw [pow_apply, pow_apply, map_pow] }

lemma up_apply {A : CommAlgCat.{0} k} (x : A) :
    (up p n A x : A) = x ^ (p ^ n) := pow_apply ..

lemma square {A B : CommAlgCat.{0} k} (f : A ⟶ B) :
    f ≫ up p n B = up p n A ≫ restrictMap _ f := by
  ext x
  change pow p n B (f.hom x) = f.hom (pow p n A x)
  rw [pow_apply, pow_apply, map_pow]

def shift (X : Space k) : X ⟶ X.baseChange (pow p n k) where
  app := X.map (up p n _)
  naturality f x := by
    rw [← X.map_comp, square, X.map_comp]
    rfl

def shiftGD (G : GD X) :
    G.Map (G.scalarChange (pow p n k)) (shift p n X) where
  arr := shift p n _
  src := G.src.naturality _
  tgt := G.tgt.naturality _
  comp := G.map_comp _

def shiftLine (M : Line X) : Line X :=
  ⟨(pull (shift p n X)).obj ((QC.baseChange (pow p n k)).obj M.sheaf),
    fun _ x => M.isLine ((shift p n X).app x)⟩

def shiftE {G : GD X} (E : ELine G) : ELine G :=
  ⟨(EQC.pull (shiftGD p n G)).obj ((EQC.scalarChange _).obj E.sheaf), (shiftLine p n E.val).isLine⟩

lemma pe (X : Space k) : PerfectEquiv p (shift p n X) := by
  intro A _
  have f : Function.Bijective (pow p n A) := by
    rw [pow, RingHom.coe_pow]
    exact (pfrobEquiv A p).bijective.iterate _
  have : IsIso (up p n A) := (ConcreteCategory.isIso_iff_bijective ..).mpr f
  apply Function.bijective_iff_has_inverse.mpr
  exact ⟨X.map (inv (up p n A)), fun x => by
    change X.map _ (X.map _ _) = _
    rw [← X.map_comp, IsIso.hom_inv_id, X.map_id],
    fun y => by
      change X.map _ (X.map _ _) = _
      erw [← X.map_comp, IsIso.inv_hom_id, X.map_id]⟩

variable {B : Space k} {ι : Type} (f : X ⟶ ProjSpace B ι)

open ProjSpace

def slip : X ⟶ ProjSpace B ι where
  app x := ⟨(f.app x).base, (f.app ((shift p n _).app x)).pt⟩
  naturality φ x := by
    symm
    refine Grass.map_eq_iff.mpr ⟨((f ≫ π B ι).naturality φ x).symm, ?_⟩
    exact Grass.pt_map_eq ((shift p n X ≫ f.baseChange (pow p n k)).naturality φ x).symm

def glove :
    Glove (shiftLine p n ((O1 B ι).pull f)) (O1 B ι) :=
  ⟨slip p n f, .refl _⟩

lemma slip_pe (hf : PerfectEquiv p f) : PerfectEquiv p (slip p n f) := by
  intro A _
  have b := pe p n B A
  have q := pe p n (ProjSpace B ι) A
  let g : ProjSpace B ι A → ((ProjSpace B ι).baseChange (pow p n k)) A :=
    fun x => ⟨(shift p n B).app x.base, x.pt⟩
  have bg : Function.Bijective g := by
    constructor
    · rintro ⟨u, r⟩ ⟨v, s⟩ e
      obtain rfl : u = v := b.injective (Grass.Point.mk.inj e).1
      have : r = s := eq_of_heq (Grass.Point.mk.inj e).2
      rw [this]
    · rintro ⟨v, s⟩
      obtain ⟨u, rfl⟩ := b.surjective v
      exact ⟨⟨u, s⟩, rfl⟩
  apply (Function.Bijective.of_comp_iff' bg _).mp
  have e : g ∘ (slip p n f).app = (shift p n (ProjSpace B ι)).app ∘ f.app := by
    funext x
    change (Grass.Point.mk ((shift p n B).app (f.app x).base) (f.app (X.map (up p n A) x)).pt : ProjSpace B ι (Test p n A)) = _
    rw [f.naturality]
    rfl
  rw [e]
  exact q.comp (hf A)

end Slip
end OAI.NumberTheory.Langlands.AG.Wing
