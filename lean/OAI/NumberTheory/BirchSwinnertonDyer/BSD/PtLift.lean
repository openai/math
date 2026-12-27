module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtDetect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtHigh
public import Mathlib.Order.Filter.Prod

/-!
# Building transactions, Sat arrows, and stacks by their action on vectors

Given a point relation R (for stacks, points × points → points) that is
consistent with raised points, it suffices for high degrees to exhibit
some isomorphism (morphism for Sat) carrying vectors to related vectors.
The naturality compatibility follows, as morphisms here are determined
by their action on vectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open CategoryTheory Limits Filter P2 SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A]
variable [AddCommGroup B] [PartialOrder B]
variable [AddCommGroup H] [PartialOrder H]

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable [IsOrderedAddMonoid H] [IsDirectedOrder H]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}

variable [HasVectors C] [HasVectors D] [HasVectors E]
variable [VectorSpan C] [VectorSpan D] [VectorSpan E]


namespace P2.Pt

/-- Point relation compatible with the preorder after testing degrees. -/
def Consistent (R : Pt X → Pt Y → Prop) : Prop :=
  ∀ ⦃x y x' y'⦄, R x y → R x' y' → x ≤ x' → y.deg ≤ y'.deg → y ≤ y'

omit [LinearOrder I] [LinearOrder J] [VectorSpan C] [VectorSpan D] in
theorem Consistent.extend {R : Pt X → Pt Y → Prop} (h : Consistent R)
    (hY : s.IsWeak Y) {g : Pt X → Pt Y} (hg : Flow r s g)
    (high : ∀ᶠ d in r.high, ∀ v, R ⟨d,v⟩ (g ⟨d,v⟩))
    (x : Pt X) (hex : ∃ y, y.deg = (g x).deg ∧ R x y) :
    R x (g x) := by
  obtain ⟨y,d,hy⟩ := hex
  suffices y = g x by rwa [← this]
  refine eq_of_le (hg.ge_of_high hY d.le ?_) d
  filter_upwards [high] with e he using
    fun h' => h hy (he _) (x.le_raise h')
      (d.le.trans (Pt.deg_mono (hg.mono (x.le_raise h'))))

end P2.Pt

namespace P2.Txn

/-- The point relation is realized in specified degrees. -/
def Realizes (F : C ⥤ D) [Vec.Push F] (R : Pt X → Pt Y → Prop) (d : T) (e : U) : Prop :=
  (Concentrated X d → Concentrated Y e) ∧
    ∃ i : F.obj ((Γ X).obj d) ≅ (Γ Y).obj e,
      ∀ v, R ⟨d,v⟩ ⟨e,(Vec.push F v).ap i.hom⟩


theorem lift_pt_high (F : C ⥤ D) [Vec.Push F] [Vec.SpanPush F]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (τ : TMap T U) (rays : τ.Rays r s)
    (hX : r.IsWeak X) (hY : s.IsWeak Y)
    (hx : r.ConcentratedHigh (RΓ X)) (sp : r.SpannedHigh X)
    (R : Pt X → Pt Y → Prop) (hr : Pt.Consistent R)
    (high : ∀ᶠ d in r.high, Realizes F R d (τ d)) :
    ∃ S : Txn F τ X Y, ∀ᶠ d in r.high, ∀ v, R ⟨d,v⟩ (S.pt ⟨d,v⟩) := by
  let p d := Concentrated X d ∧ Vec.Spanned ((Γ X).obj d) ∧ Realizes F R d (τ d)
  choose app ha using fun (d) (h : p d) => h.2.2.2
  let seed : Seed F τ r s X Y :=
    ⟨p, hx.and (sp.and high), rays, hX, hY, hx, fun h => h.2.2.1 h.1, app _, by
      intro x y a b h
      refine (a.2.1.push F).ext ((b.2.1.push F).iso (app _ b)).spanned ?_
      rintro _ ⟨v,-,rfl⟩
      rw [Vec.ap_comp, Vec.ap_comp, Vec.push_ap]
      have e := hr (ha _ a v) (ha _ b _) (Pt.le_raise _ h) (τ.monotone h)
      exact (Pt.val_ap_of_le e).symm⟩
  obtain ⟨S,hS⟩ := extendable seed
  refine ⟨S,?_⟩
  filter_upwards [seed.hp] with d h
  dsimp only [pt, vec]
  rw [hS h]
  exact ha _ h

theorem lift_pt (F : C ⥤ D) [Vec.Push F] [Vec.SpanPush F]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (τ : TMap T U) (rays : τ.Rays r s)
    (hX : r.IsWeak X) (hY : s.IsWeak Y)
    (hx : r.ConcentratedHigh (RΓ X)) (sp : r.SpannedHigh X)
    (R : Pt X → Pt Y → Prop) (hr : Pt.Consistent R)
    (all : ∀ d, Realizes F R d (τ d)) :
    ∃ S : Txn F τ X Y, ∀ x, R x (S.pt x) := by
  obtain ⟨S,hS⟩ := lift_pt_high F τ rays hX hY hx sp R hr (Eventually.of_forall all)
  refine ⟨S,fun x => hr.extend hY (S.flow rays) hS x ?_⟩
  obtain ⟨_,_,hi⟩ := all x.deg
  refine ⟨_,?_,hi x.val⟩; rfl

end P2.Txn

namespace SharedCat.Sat

def Realizes {Y : Sh I T C} (R : Pt X → Pt Y → Prop) (d e : T) : Prop :=
  ∃ f : (P2.Γ X).obj d ⟶ (P2.Γ Y).obj e,
    ∀ v, R ⟨d,v⟩ ⟨e,v.ap f⟩

variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]
variable [HasColimitsOfShape (Cut A) C]
variable {Y : Sh I T C}


theorem lift_pt_high (d : T)
    (hX : r.IsSheaf X) (hY : r.IsSheaf Y)
    (sx : r.SpannedHigh X) (sy : r.SpannedHigh Y)
    (R : Pt X → Pt Y → Prop) (hr : Pt.Consistent R)
    (high : ∀ᶠ x in r.high, Realizes R x (x + d)) :
    ∃ f : Sat X Y d, ∀ᶠ x in r.high, ∀ v, R ⟨x,v⟩ (f.pt ⟨x,v⟩) := by
  let p x := Vec.Spanned ((P2.Γ X).obj x) ∧ Vec.Spanned ((P2.Γ Y).obj (x + d)) ∧
    Realizes R x (x + d)
  have hp : ∀ᶠ x in r.high, p x := sx.and (((r.high_shift d).eventually sy).and high)
  choose app ha using fun (x) (h : p x) => h.2.2
  obtain ⟨f,hf⟩ := hX.sat_lift_high hY hp app (by
    intro x y a b h
    apply a.1.ext b.2.1
    intro v _
    rw [Vec.ap_comp, Vec.ap_comp]
    have e := hr (ha _ a v) (ha _ b _) (Pt.le_raise _ h) (add_le_add_left h _)
    exact (Pt.val_ap_of_le e).symm)
  refine ⟨f,?_⟩
  filter_upwards [hp] with x h
  intro v
  dsimp only [pt]
  erw [hf _ h]
  exact ha _ h v

theorem lift_pt (d : T)
    (hX : r.IsSheaf X) (hY : r.IsSheaf Y)
    (sx : r.SpannedHigh X) (sy : r.SpannedHigh Y)
    (R : Pt X → Pt Y → Prop) (hr : Pt.Consistent R)
    (all : ∀ x, Realizes R x (x + d)) :
    ∃ f : Sat X Y d, ∀ x, R x (f.pt x) := by
  obtain ⟨f,hf⟩ := lift_pt_high d hX hY sx sy R hr (Eventually.of_forall all)
  refine ⟨f,fun x => hr.extend hY.toIsWeak (f.flow r) hf x ?_⟩
  obtain ⟨_,hi⟩ := all x.deg
  refine ⟨_,?_,hi x.val⟩; rfl

end SharedCat.Sat

namespace P2

def Pt.Consistent₂ (R : Pt X → Pt Y → Pt Z → Prop) : Prop :=
  ∀ ⦃x y z x' y' z'⦄, R x y z → R x' y' z' →
    x ≤ x' → y ≤ y' → z.deg ≤ z'.deg → z ≤ z'

namespace Stack

def Realizes (μ : BiAdd C D E) [Vec.Prod μ] (R : Pt X → Pt Y → Pt Z → Prop)
    (d : T) (e : U) (k : V) : Prop :=
  (Concentrated X d → Concentrated Y e → Concentrated Z k) ∧
    ∃ i : μ.obj ((Γ X).obj d) ((Γ Y).obj e) ≅ (Γ Z).obj k,
      ∀ v w, R ⟨d,v⟩ ⟨e,w⟩ ⟨k,(Vec.prod μ v w).ap i.hom⟩


theorem lift_pt_high (μ : BiAdd C D E) [Vec.Prod μ] [Vec.SpanProd μ]
    (τ : TMap₂ T U V)
    (rl : ∀ x, (τ.left x).Rays s t)
    (rr : ∀ y, (τ.right y).Rays r t)
    (hX : r.IsWeak X) (hY : s.IsWeak Y) (hZ : t.IsWeak Z)
    (hx : r.ConcentratedHigh (RΓ X)) (hy : s.ConcentratedHigh (RΓ Y))
    (sx : r.SpannedHigh X) (sy : s.SpannedHigh Y)
    (el : ∀ᶠ x in r.high,
        PreservesFiniteLimits (μ.left ((Γ X).obj x)) ∧
        PreservesFiniteColimits (μ.left ((Γ X).obj x)))
    (er : ∀ y,
        PreservesFiniteLimits (μ.right ((Γ Y).obj y)) ∧
        PreservesFiniteColimits (μ.right ((Γ Y).obj y)))
    (R : Pt X → Pt Y → Pt Z → Prop) (hr : Pt.Consistent₂ R)
    (high : ∀ᶠ xy in r.high ×ˢ s.high, Realizes μ R xy.1 xy.2 (τ xy.1 xy.2)) :
    ∃ S : Stack μ τ X Y Z, ∀ᶠ xy in r.high ×ˢ s.high, ∀ v w,
      R ⟨xy.1,v⟩ ⟨xy.2,w⟩ (S.pt ⟨xy.1,v⟩ ⟨xy.2,w⟩) := by
  obtain ⟨a,ha,b,hb,loc⟩ := eventually_prod_iff.mp high
  let p x := a x ∧ Concentrated X x ∧ Vec.Spanned ((Γ X).obj x) ∧
      PreservesFiniteLimits (μ.left ((Γ X).obj x)) ∧
      PreservesFiniteColimits (μ.left ((Γ X).obj x))
  let q y := b y ∧ Concentrated Y y ∧ Vec.Spanned ((Γ Y).obj y)
  choose app ha' using fun (x y) (j : p x) (k : q y) => (loc j.1 k.1).2
  let seed : Seed μ τ r s t X Y Z :=
    ⟨p, ha.and (hx.and (sx.and el)), q, hb.and (hy.and sy),
     rl, rr, hX, hY, hZ, hx, hy,
     fun j k => (loc j.1 k.1).1 j.2.1 k.2.1,
     fun j => j.2.2.2, er, app _ _, by
      intro x y x' y' j k j' k' h h'
      refine (j.2.2.1.prod k.2.2 μ).ext
        ((j'.2.2.1.prod k'.2.2 μ).iso (app _ _ j' k')).spanned ?_
      rintro _ ⟨v,-,w,-,rfl⟩
      rw [Vec.ap_comp, Vec.ap_comp, Vec.prod_ap]
      have e := hr (ha' _ _ j k v w) (ha' _ _ j' k' _ _)
        (Pt.le_raise _ h) (Pt.le_raise _ h') (τ.monotone h h')
      exact (Pt.val_ap_of_le e).symm⟩
  obtain ⟨S,hS⟩ := extendable seed
  refine ⟨S,?_⟩
  filter_upwards [seed.hp.prod_mk seed.hq] with xy h
  dsimp only [pt, vec]
  rw [hS h.1 h.2]
  exact ha' _ _ h.1 h.2

theorem lift_pt (μ : BiAdd C D E) [Vec.Prod μ] [Vec.SpanProd μ]
    (τ : TMap₂ T U V)
    (rl : ∀ x, (τ.left x).Rays s t)
    (rr : ∀ y, (τ.right y).Rays r t)
    (hX : r.IsWeak X) (hY : s.IsWeak Y) (hZ : t.IsWeak Z)
    (hx : r.ConcentratedHigh (RΓ X)) (hy : s.ConcentratedHigh (RΓ Y))
    (sx : r.SpannedHigh X) (sy : s.SpannedHigh Y)
    (el : ∀ᶠ x in r.high,
        PreservesFiniteLimits (μ.left ((Γ X).obj x)) ∧
        PreservesFiniteColimits (μ.left ((Γ X).obj x)))
    (er : ∀ y,
        PreservesFiniteLimits (μ.right ((Γ Y).obj y)) ∧
        PreservesFiniteColimits (μ.right ((Γ Y).obj y)))
    (R : Pt X → Pt Y → Pt Z → Prop) (hr : Pt.Consistent₂ R)
    (all : ∀ x y, Realizes μ R x y (τ x y)) :
    ∃ S : Stack μ τ X Y Z, ∀ x y, R x y (S.pt x y) := by
  obtain ⟨S,hS⟩ := lift_pt_high μ τ rl rr hX hY hZ hx hy sx sy el er R hr
    (.of_forall fun _ => all _ _)
  have hex x y : ∃ z, z.deg = (S.pt x y).deg ∧ R x y z := by
    obtain ⟨_,_,hi⟩ := all x.deg y.deg
    refine ⟨_,?_,hi x.val y.val⟩; rfl
  refine ⟨S,fun x y => ?_⟩
  have h : Pt.Consistent (fun x => R x y) := fun _ _ _ _ a b c => hr a b c le_rfl
  apply h.extend hZ (S.flow_right y (rr _)) _ x (hex x y)
  filter_upwards [hS.curry] with d hd v
  have h' : Pt.Consistent (R ⟨d,v⟩) := fun _ _ _ _ a b => hr a b le_rfl
  exact h'.extend hZ (S.flow_left _ (rl _)) (hd.mono fun _ he => he v) y (hex _ _)

end Stack
end P2
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
