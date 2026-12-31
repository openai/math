module

public import Mathlib.Order.Filter.Basic
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub
public import OAI.NumberTheory.Langlands.PiCat
public import OAI.NumberTheory.Langlands.MulFrame

/-!
# Seats at a tensor limit
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open Filter

variable {I : Type} {L : Filter I}
  {C : I → Ac} {D : Ac} [∀ i, Tensor (C i)] [Tensor D]

def playerCoord {C : I → Ac} {s : FullSub (Ac.pi C)} {X Y : s.cat}
    (f : Mor X Y) (i : I) : Mor (X.1 i) (Y.1 i) := (s.incl.map f).coord i

/-- A limit functor on a full subcategory of sequences. -/
structure Aud (L : Filter I) (C : I → Ac) (D : Ac) [∀ i, Tensor (C i)] [Tensor D] where
  s : FullSub (Ac.pi C)
  [mul : s.MulClosed]
  [uni : s.UnitClosed]
  t : TFun s.cat D
  congr {X Y : s.cat} (a b : Mor X Y) :
    (∀ᶠ i in L, playerCoord a i = playerCoord b i) → t.map a = t.map b

attribute [instance] Aud.mul Aud.uni

namespace Aud

structure Seat (m : Aud L C D) where
  seq : m.s.cat
  out : D
  iso : IsoA (m.t seq) out

@[instance_reducible] def seat (m : Aud L C D) (X : m.s.cat) : Seat m :=
  ⟨X,m.t X,.refl _⟩

@[instance_reducible] def unit (m : Aud L C D) : Seat m :=
  ⟨_,_,m.t.unit.symm⟩

/-- Pointwise heterogeneous identity with matching endpoints. -/
structure Like {C : Ac} {X Y X' Y' : C} (a : Mor X Y) (b : Mor X' Y') : Prop where
  src : X = X'
  tgt : Y = Y'
  arrow : HEq a b

namespace Like

variable {C : Ac} {X Y Z X' Y' Z' : C}
    {a : Mor X Y} {a' : Mor X' Y'}

theorem refl (a : Mor X Y) : Like a a := ⟨rfl,rfl,.refl _⟩
theorem aid_eq : X = X' → Like (aid X) (aid X') := by rintro rfl; exact refl _

theorem seq {b : Mor Y Z} {b' : Mor Y' Z'} :
    Like a a' → Like b b' → Like (a ≫ₐ b) (a' ≫ₐ b') := by
  rintro ⟨rfl,rfl,k⟩ ⟨_,rfl,h⟩; cases k; cases h; exact refl _

theorem add {b : Mor X Y} {b' : Mor X' Y'} :
    Like a a' → Like b b' → Like (a + b) (a' + b') := by
  rintro ⟨rfl,rfl,k⟩ ⟨_,_,h⟩; cases k; cases h; exact refl _

theorem exists_of_eq (e : X = X') (f : Y = Y') (b : Mor X' Y') :
    ∃ a : Mor X Y, Like a b := by cases e; cases f; exact ⟨_,refl _⟩

theorem map {D : Ac} (F : AF C D) : Like a a' → Like (F.map a) (F.map a') := by
  rintro ⟨rfl,rfl,k⟩; cases k; exact refl _

variable [Tensor C]

theorem tensor {W W'} {b : Mor Z W} {b' : Mor Z' W'} :
    Like a a' → Like b b' → Like (a ⊗ₐ b) (a' ⊗ₐ b') := by
  rintro ⟨rfl,rfl,k⟩ ⟨rfl,rfl,h⟩; cases k; cases h; exact refl _

theorem assoc : X = X' → Y = Y' → Z = Z' →
    Like (tAssoc X Y Z).hom (tAssoc X' Y' Z').hom := by
  rintro rfl rfl rfl; exact refl _

theorem braid : X = X' → Y = Y' →
    Like (tBraid X Y).hom (tBraid X' Y').hom := by
  rintro rfl rfl; exact refl _

theorem lunit : X = X' →
    Like (tLUnit X).hom (tLUnit X').hom := by
  rintro rfl; exact refl _

theorem runit : X = X' →
    Like (tRUnit X).hom (tRUnit X').hom := by
  rintro rfl; exact refl _

end Like

namespace Seat

variable {m : Aud L C D} (x y : m.Seat) (p : I → Prop)

@[instance_reducible]
def tensor : m.Seat :=
  ⟨_,_,m.t.mulFrame x.iso y.iso⟩

def Calls (X : ∀ i, p i → C i) : Prop :=
  ∀ᶠ i in L, ∀ h, x.seq.1 i = X i h

def Holds {X Y : ∀ i, p i → C i} (a : ∀ i h, Mor (X i h) (Y i h))
    (f : Mor x.out y.out) : Prop :=
  ∃ t : Mor x.seq y.seq,
    (∀ᶠ i in L, ∀ h, Like (playerCoord t i) (a i h)) ∧
    m.t.atMor x.iso y.iso t = f

theorem unit (m : Aud L C D) : m.unit.Calls p (fun _ _ => tUnit _) :=
  .of_forall fun _ _ => rfl

variable {x y p} {z w : m.Seat} {X Y Z W : ∀ i, p i → C i}
  {a : ∀ i h, Mor (X i h) (Y i h)} {f : Mor x.out y.out}

namespace Calls
variable (hx : x.Calls p X) (hy : y.Calls p Y)
include hx

theorem id : x.Holds x p (fun i h => aid (X i h)) (aid _) :=
  ⟨aid _,hx.mono (fun _ e h => Like.aid_eq (e h)),m.t.atMor_aid _⟩

include hy

theorem run (a : ∀ i h, Mor (X i h) (Y i h)) : ∃ f, x.Holds y p a f := by
  have : ∀ᶠ i in L, ∃ t : Mor (x.seq.1 i) (y.seq.1 i), ∀ h, Like t (a i h) := by
    filter_upwards [hx,hy] with i r s
    by_cases h : p i
    · obtain ⟨t,ht⟩ := Like.exists_of_eq (r h) (s h) (a i h)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun k => (h k).elim⟩
  let r (i) := Classical.epsilon (fun t : Mor (x.seq.1 i) (y.seq.1 i) => ∀ h, Like t (a i h))
  let t : Mor x.seq y.seq := Ac.piMor (X := x.seq.1) (Y := y.seq.1) r
  exact ⟨_,t,this.mono (fun _ => Classical.epsilon_spec),rfl⟩

theorem tensor : (x.tensor y).Calls p (fun i h => X i h ⊗ₒ Y i h) := by
  filter_upwards [hx,hy] with i r s h
  rw [← r, ← s]; rfl

end Calls

namespace Holds
variable (hf : x.Holds y p a f)
include hf

theorem unique {q : I → Prop} {X' Y' : ∀ i, q i → C i}
    {b : ∀ i h, Mor (X' i h) (Y' i h)}
    {g} (hg : x.Holds y q b g)
    (e : ∀ᶠ i in L, ∃ h k, HEq (a i h) (b i k)) :
    f = g := by
  obtain ⟨t,ht,rfl⟩ := hf
  obtain ⟨u,hu,rfl⟩ := hg
  have k : m.t.map t = m.t.map u := by
    apply m.congr
    filter_upwards [ht,hu,e] with i ht hu e
    obtain ⟨h,k,v⟩ := e
    exact eq_of_heq ((ht h).arrow.trans (v.trans (hu k).arrow.symm))
  unfold AF.atMor
  rw [k]

theorem uniq (hp : ∀ᶠ i in L, p i) {b : ∀ i h, Mor (X i h) (Y i h)}
    {g} (hg : x.Holds y p b g) (e : ∀ i h, a i h = b i h) :
    f = g :=
  hf.unique hg (hp.mono fun i h => ⟨h,h,heq_of_eq (e i h)⟩)

theorem seq {b : ∀ i h, Mor (Y i h) (Z i h)} {g} (hg : y.Holds z p b g) :
    x.Holds z p (fun i h => a i h ≫ₐ b i h) (f ≫ₐ g) := by
  obtain ⟨t,ht,rfl⟩ := hf
  obtain ⟨u,hu,rfl⟩ := hg
  exact ⟨t ≫ₐ u,(ht.and hu).mono (fun _ k h => (k.1 h).seq (k.2 h)),m.t.atMor_seq ..⟩

theorem add {b : ∀ i h, Mor (X i h) (Y i h)} {g} (hg : x.Holds y p b g) :
    x.Holds y p (fun i h => a i h + b i h) (f + g) := by
  obtain ⟨t,ht,rfl⟩ := hf
  obtain ⟨u,hu,rfl⟩ := hg
  exact ⟨t + u,(ht.and hu).mono (fun _ k h => (k.1 h).add (k.2 h)),m.t.atMor_add ..⟩

theorem tensor {b : ∀ i h, Mor (Z i h) (W i h)} {g} (hg : z.Holds w p b g) :
    (x.tensor z).Holds (y.tensor w) p (fun i h => a i h ⊗ₐ b i h) (f ⊗ₐ g) := by
  obtain ⟨t,ht,rfl⟩ := hf
  obtain ⟨u,hu,rfl⟩ := hg
  exact ⟨t ⊗ₐ u,(ht.and hu).mono (fun _ k h => (k.1 h).tensor (k.2 h)),m.t.atMor_tMap ..⟩

end Holds

theorem Calls.iso (hx : x.Calls p X) (hy : y.Calls p Y)
    (hp : ∀ᶠ i in L, p i) (a : ∀ i h, IsoA (X i h) (Y i h)) :
    ∃ e : IsoA x.out y.out, x.Holds y p (fun i h => (a i h).hom) e.hom ∧
      y.Holds x p (fun i h => (a i h).inv) e.inv := by
  obtain ⟨f,hf⟩ := hx.run hy (fun i h => (a i h).hom)
  obtain ⟨g,hg⟩ := hy.run hx (fun i h => (a i h).inv)
  exact ⟨⟨f,g,
    (hf.seq hg).uniq hp hx.id (fun _ _ => IsoA.hom_inv _),
    (hg.seq hf).uniq hp hy.id (fun _ _ => IsoA.inv_hom _)⟩,hf,hg⟩

theorem Calls.assoc (hx : x.Calls p X) (hy : y.Calls p Y) (hz : z.Calls p Z) :
    ((x.tensor y).tensor z).Holds (x.tensor (y.tensor z)) p
      (fun i h => (tAssoc (X i h) (Y i h) (Z i h)).hom) (tAssoc _ _ _).hom := by
  refine ⟨(tAssoc _ _ _).hom,?_,m.t.atMor_tAssoc ..⟩
  filter_upwards [hx,hy,hz] with i ex ey ez h
  exact Like.assoc (ex h) (ey h) (ez h)

theorem Calls.braid (hx : x.Calls p X) (hy : y.Calls p Y) :
    (x.tensor y).Holds (y.tensor x) p
      (fun i h => (tBraid (X i h) (Y i h)).hom) (tBraid _ _).hom := by
  refine ⟨(tBraid _ _).hom,?_,m.t.atMor_tBraid ..⟩
  filter_upwards [hx,hy] with i ex ey h
  exact Like.braid (ex h) (ey h)

theorem Calls.lunit (hx : x.Calls p X) :
    (m.unit.tensor x).Holds x p
      (fun i h => (tLUnit (X i h)).hom) (tLUnit _).hom := by
  refine ⟨(tLUnit _).hom,?_,m.t.atMor_tLUnit ..⟩
  filter_upwards [hx] with i ex h
  exact Like.lunit (ex h)

theorem Calls.runit (hx : x.Calls p X) :
    (x.tensor m.unit).Holds x p
      (fun i h => (tRUnit (X i h)).hom) (tRUnit _).hom := by
  refine ⟨(tRUnit _).hom,?_,m.t.atMor_tRUnit ..⟩
  filter_upwards [hx] with i ex h
  exact Like.runit (ex h)

end Seat
end Aud
end OAI.CategoryTheory.Langlands
