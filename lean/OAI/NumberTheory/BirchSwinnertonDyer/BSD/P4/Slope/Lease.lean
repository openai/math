module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Print
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.View.Clip


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open SharedCat Rect P3.Stars

variable {n : ℕ} {K : Ridge n} {p : Cfg} {C : Type*} [Category* C] [Abelian C]
variable {r : Rate p}

open Log P3.Global Category

universe u

abbrev Seats := AddCommGrpCat.{max 1 u}

variable {I : Type} {R : Type u} [Ring R] {σ : Supports I R} {s : PathShape I n}
variable {A D : Type} [Quiver.{0} A] [Quiver.{0} D]

/-- A lease identifies the retained vertices in a path of
quiver diagrams with evaluations of a common raw quiver. -/
structure Lease (W : Walk σ s) (X : View A (Log.Raw R))
    (P : Track n (View A Seats.{u})) (O : Zig n → A → Prop) where
  over i : X.OverOn (O i) (shard σ s i)
  entry i {v} (h : O i v) :
    (W.give i).obj (RawOver.lift _ ((over i).obj h)) ≅ (P.obj i).obj v
  nav i {v w} (f : v ⟶ w) (h k) :
    (W.give i).map ((over i).lifted f h k) ≫ (entry i k).hom =
      (entry i h).hom ≫ (P.obj i).map f
  turn {i j} (a : i ⟶ j) {v} (h : O i v) (k : O j v) :
    (W.take a).app _ ≫ (entry j k).hom = (entry i h).hom ≫ (P.map a).app v

namespace Lease

variable {W : Walk σ s} {X : View A (Log.Raw R)} {P : Track n (View A Seats.{u})}
    {O : Zig n → A → Prop} (L : Lease W X P O)

def pre (φ : D ⥤q A) (o : Zig n → D → Prop) (le : ∀ i v, o i v → O i (φ.obj v)) :
    Lease W (X.pre φ) (P.post (View.preFunctor φ)) o where
  over i := ((L.over i).pre φ).fewer (le i)
  entry i _ h := L.entry i (le i _ h)
  nav i _ _ f _ _ := L.nav i (φ.map f) _ _
  turn a _ _ _ := L.turn a _ _

variable {i j : Zig n} {v w : A}

abbrev house (h : O i v) := RawOver.lift _ ((L.over i).obj h)

def tag {h : O i v} {B : RawOver (shard σ s i)} (e : B ≅ L.house h) :
    (W.give i).obj B ≅ (P.obj i).obj v :=
  (W.give i).mapIso e ≪≫ L.entry i h

lemma tag_nav {h : O i v} {k : O i w} {B E : RawOver (shard σ s i)}
    (e : B ≅ L.house h) (d : E ≅ L.house k) (f : v ⟶ w) (b : B ⟶ E)
    (eq : b.raw ≫ d.hom.raw = e.hom.raw ≫ X.map f) :
    (W.give i).map b ≫ (L.tag d).hom = (L.tag e).hom ≫ (P.obj i).map f := by
  have hw : b ≫ d.hom = e.hom ≫ (L.over i).lifted f h k := Proj.Hom.raw_ext eq
  simp only [tag, Iso.trans_hom, Functor.mapIso_hom]
  rw [← assoc, ← Functor.map_comp, hw, Functor.map_comp, assoc, L.nav, assoc]


lemma tag_turn (a : i ⟶ j) {h : O i v} {k : O j v} {B : RawOver (shard σ s j)}
    (e : (importZone σ s a).obj B ≅ L.house h) (d : B ≅ L.house k)
    (eq : e.hom.raw = d.hom.raw) :
    (W.take a).app B ≫ (L.tag d).hom = (L.tag e).hom ≫ (P.map a).app v := by
  have hw : e.hom = (importZone σ s a).map d.hom := Proj.Hom.raw_ext eq
  simp only [tag, Iso.trans_hom, Functor.mapIso_hom]
  rw [← NatTrans.naturality_assoc, hw, L.turn a h k, assoc]
  rfl

end Lease

/-! ### A single retained vertex -/


lemma Back.block {Y : Track n C} (y : Back Y) (i : Fin n)
    (p : Y.obj (.left i) ⟶ Y.obj (.right i))
    (eq : Y.map (.back i) ≫ p = Y.map (.next i))
    (z : Y.map (.f i) ≫ p ≫ Y.map (.g i) = 0) :
    y.step i = 0 := by
  have := y i
  rw [step, ← eq, assoc, IsIso.inv_hom_id_assoc, z]

namespace Walk

variable (W : Walk σ s) (B : Log.Raw R) (b : ∀ i, B.over (shard σ s i))

@[instance_reducible]
def ticket : Track n Seats.{u} where
  obj i := (W.give i).obj (RawOver.lift B (b i))
  map {_ j} a := (W.take a).app (RawOver.lift B (b j))

private lemma back : Back (W.ticket B b) := by
  intro i
  change IsIso ((W.take (.back i)).app _)
  erw [W.take_back]
  exact IsIso.id _


omit [Abelian C] in
private lemma triple {X : C} {x y z : X ⟶ X} (h : x = 𝟙 _) (j : y = 𝟙 _) (k : z = 𝟙 _) :
    x ≫ y = z := by rw [h, j, k, id_comp]

lemma ticket_van : Van 1 (W.ticket B b) := by
  refine Van.one (W.back B b) fun i => ?_
  let U := LtoAll σ (s.v i.castSucc) (s.a i) (s.v i.succ)
  let p := 𝟙 ((RawOver.enlarge U).obj (RawOver.lift B (b (.left i))))
  refine Back.block _ _ ((charge (W.link i).N).map p) ?_ ?_
  · exact triple (W.take_back i (RawOver.lift B (b (.left i)))) ((charge (W.link i).N).map_id _)
      (W.take_next i (RawOver.lift B (b (.right i))))
  · exact annul (X := RawOver.lift _ (b (.left i))) (Z := RawOver.lift _ (b (.right i)))
      (W.link i) p fun j k => AddSubgroup.subset_closure
        ⟨_, σ.mono Set.subset_union_left (b (.left i) j k), 1, one_mem _, (mul_one _).symm⟩

end Walk

lemma Lease.vertex {W : Walk σ s} {X : View A (Log.Raw R)} {P : Track n (View A Seats.{u})}
    {O : Zig n → A → Prop} (L : Lease W X P O)
    (v : A) (h : ∀ i, O i v) : Van 1 (P.post (View.eval v)) :=
  (W.ticket_van (X.obj v) fun i => (L.over i).obj (h i)).push
    ⟨fun i => (L.entry i (h i)).hom, fun a => L.turn a (h _) (h _)⟩
    (fun i => (L.entry i (h i)).isIso_hom)


/-! ### Leased frames -/

abbrev Parade.Key (P : Parade K Seats.{u} r) (W : Walk σ s) (X : Rect.Raw p (Log.Raw R)) :=
  Lease W X P.raw (fun i v => v.face ⊆ K.list i)

namespace Roster

variable {M : Type} (T : Roster n p M Seats.{u})

abbrev inks : Track n (Inks p M Seats.{u}) :=
  ⟨fun i => (T.paint i).ink, fun a => T.move a⟩

abbrev Key (W : Walk σ s) (X : Inks p M (Log.Raw R)) :=
  Lease W X T.inks (fun i v => (v.face : Set ℝ) ⊆ T.axes i)

variable {T} {W : Walk σ s} {X : Inks p M (Log.Raw R)}

def toFrame (L : T.Key W X) (d : T.Drill K r) :
    (T.parade d).Key W (X.pigment .main) :=
  L.pre (Ink.fromFrame .main) _ (fun i _ h => (Finset.coe_subset.mpr h).trans (d.sub i))


theorem via [Finite M] {m : ℤ} (hm : 0 ≤ m) (k : K.Long m)
    (L : T.Key W X) (d : T.Drill K r)
    (h : ∀ (P : Parade K Seats.{u} r),
      P.Key W (X.pigment .main) → Snow 5 m P.V) :
    Van 5 (H T.marked m) :=
  have hv (i) : ((Ink.base : Ink p M).face : Set ℝ) ⊆ T.axes i := by
    change ((∅ : Finset ℝ) : Set ℝ) ⊆ _
    simp
  T.roster hm k d ((L.vertex .base hv).longer (by decide)) (h _ (toFrame L d))

end Roster

end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
